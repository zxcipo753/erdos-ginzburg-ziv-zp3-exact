"""Exact rational verification of the effective prime threshold p >= 2^131.

Pure Python 3 standard library, exact integer and Fraction arithmetic only,
zero floating-point operations, and zero AST Assert nodes.

Verifies every parameter inequality for the multiplicative-growth Fourier
reservoirs (G_0 = 393217, G_1 = 6300 * 2^29 + 1), planar width reset,
three concentric planar rectangles Q_c subset Q_m subset Q_b, superlattice
medial-triangle and exterior-side charges, 4D Steinitz-rearrangement final
shaving, and both full-rank deficit bounds (< 1/8) for every prime p >= 2^131.
"""

from fractions import Fraction as Q
from math import factorial, prod


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


P = 1 << 131


def sites(box):
    return prod(2 * radius + 1 for radius in box)


def determinant_bound(box):
    return factorial(len(box)) * prod(2 * radius for radius in box)


def frame_buffer(box):
    return determinant_bound(box) + 5


def final_shave(box):
    require(len(box) == 3, "The final shave requires a three-dimensional box")
    volume = 9 * prod(8 * radius + 1 for radius in box)
    return 2 * volume + 2


def check_fourier_phase(seed, growth, bits, radius):
    count = bits + 3
    budget = count * (3 * seed + growth)
    seed_count = (seed * P).__floor__()
    steps_per_bit = (growth * P / bits).__floor__()

    require(0 < seed < 1 and seed_count < P, "Seed range")
    require(seed ** 3 / 6 > Q(1, 1 << bits), "Seed density")
    require(steps_per_bit >= 10, "Insufficient greedy steps")
    require(1 + Q(3, 4) + Q(9, 32) * (1 - Q(1, 10)) > 2,
            "Greedy growth per block")
    require(2 * Q(3, 4 * 10) < Q(1, 2), "Small sine range")
    require(growth > Q(bits, P), "Fourier floor denominator")
    require(Q(bits, 2) / (growth - Q(bits, P)) <= radius,
            "Coordinate radius including both floors")
    require(Q(1 << bits, 1 << (count - 2)) < 1, "Fourier tail")
    require(2 * radius < P, "Coordinate representatives")
    return budget


def main():
    G0 = 393217
    G1 = 6300 * (1 << 29) + 1
    lam0 = check_fourier_phase(Q(1, 1 << 19), Q(10, 1 << 17), 60, G0)
    lam1 = check_fourier_phase(Q(1, 1 << 41), Q(1, 100 * (1 << 29)), 126, G1)

    initial_length = 9 - Q(8, P)
    require(initial_length - 2 * lam0 > 4, "First independent swap bases")

    # The rank-two numbers also bound all rank-one frame costs.
    first_plane = (G0, G0)
    J0 = frame_buffer(first_plane)
    plane_shave = Q(4 * J0 * sites(first_plane), P)
    first_deficit = Q(8, P) + 2 * lam0 + plane_shave
    mass_lower = 9 - first_deficit
    rho_lower = 1 - lam0 - Q(3 * J0, P)

    for box in ((G0,), first_plane):
        require(determinant_bound(box) < P, "First generated lattice index")
        require(sites(box) * frame_buffer(box) <= sites(first_plane) * J0,
                "Rank-one frame comparison")

    require(mass_lower > 8 and rho_lower > 0, "First translated body")
    require(mass_lower - 2 > 4, "One-level exclusion for quantiles")
    width_lower = rho_lower + min(rho_lower, (mass_lower - 8) / 2)
    require(width_lower > Q(37, 25), "Lower lattice width")

    wx, wy = Q(13, 6), Q(29, 4)
    require(Q(4, 3) < (wx - 1) ** 2, "Planar flatness upper bound")
    wmin = Q(37, 25)
    require(2 * wmin / (wmin - 1) + wx / 2 <= wy, "Second reset width")
    require(wx < 3 and wy < 8, "Coarse widths for the six central sites")
    require(rho_lower > Q(1, 2), "Exchange of half a unit at two sites")

    central = (16, 40)
    medium = (48, 160)
    outer = (2048, 4096)

    def tail(box):
        a, b = box
        require(rho_lower * a > wx and rho_lower * b > wy, "Median tail range")
        return wx / a + wy / b

    bc = Q(1, 1 << 14)
    bb = Q(1, 1 << 35)
    Jb = frame_buffer(outer)
    F = 3 * Jb
    require(determinant_bound(outer) < P, "Outer generated lattice index")
    require(bb * P > 4 * Jb, "Stored copies at every retained outer site")

    outer_deletion = sites(outer) * bb + Q(4 * Jb * sites(outer), P)
    medium_pool = mass_lower - tail(medium) - outer_deletion
    require(medium_pool - 2 * lam1 > 4, "Second independent swap bases")

    common_loss = first_deficit + outer_deletion + 2 * lam1
    central_mass = 9 - common_loss - tail(central) - sites(central) * bc
    require(central_mass > 8 + Q(1, 2) + Q(1, 128), "Central six-site margin")
    corner_lower = central_mass - 8
    midpoint_lower = 2 * corner_lower
    require(corner_lower > Q(1, 2), "Corner capacity")
    require(midpoint_lower > 1 + Q(1, 64), "Midpoint capacity")

    outside_selection = Q(1, 1 << 17)
    outside_available = Q(1, 66) - common_loss - tail(outer)
    require(outside_available > 3 * outside_selection, "Exterior side mass")

    ell = lam1 + Q(F, P)
    central_selection = Q(1, 1 << 15)
    nx, ny = 2 * central[1], 2 * central[0]

    def facet_cost(box):
        return nx * (box[0] + central[0]) + ny * (box[1] + central[1])

    require(facet_cost(medium) == 11520, "Central facet cost for reservoir")
    require(facet_cost(outer) == 297472, "Central facet cost for frame")
    require(facet_cost(medium) * lam1 + Q(facet_cost(outer) * F, P)
            < central_selection, "Central interior perturbation")
    require(central_selection <= bc / 2, "Central half-cap margin")
    require(ell + central_selection < 1, "Central free length")

    # Widths below 3 and 8 give corner differences below 6 and 16.
    # The columns from a corner to its adjacent midpoints are half as large.
    ux, uy = 3, 8
    index_bound = 2 * ux * uy
    require(index_bound == 48 and index_bound < P, "Six-site modular index")

    def d_coordinate_cost(box):
        return 2 + uy * (box[0] + central[0]) + ux * (box[1] + central[1])

    require(d_coordinate_cost(medium) <= 1 << 11, "Medium coordinates over D")
    require(d_coordinate_cost(outer) <= 1 << 15, "Outer coordinates over D")
    error = (1 << 11) * lam1 + Q((1 << 15) * F, P)

    medial_selection = Q(1, 128)
    require(2 * error < medial_selection / index_bound, "Superlattice margin")
    require(ell + medial_selection < 1, "Medial free length")
    require(1 + medial_selection < midpoint_lower, "Medial midpoint slack")
    require(medial_selection < corner_lower, "Medial corner slack")

    require(error < outside_selection, "Positive exterior correction")
    side_charge = error + outside_selection * (1 << 15)
    require(outside_selection * (1 << 15) == Q(1, 4), "Exterior coordinate cost")
    require(side_charge < Q(1, 2), "Exterior corner and midpoint charges")
    require(ell + outside_selection + 2 * side_charge < 1,
            "Exterior remaining midpoint mass")

    def check_final_box(box, prior_deficit):
        H = determinant_bound(box)
        J = frame_buffer(box)
        require(H < P, "Final generated lattice index")
        require(2 * max(box) < P, "Final chart injection")
        require(4 * J * H <= P, "Unrestricted integral feasibility")
        deficit = prior_deficit + Q(sites(box) * final_shave(box), P)
        require(deficit < Q(1, 8), "Final stability mass gap")
        require(2 * deficit < Q(1, 2), "Rank-three absorption budget")
        return deficit

    first_final = check_final_box((G0, G0, G0), Q(8, P) + 2 * lam0)
    second_final = check_final_box(
        (medium[0], medium[1], G1),
        common_loss + tail(medium),
    )

    require(P >= 11, "Prime range for local and deficit absorption")

    print("All parameter inequalities passed for p >= 2^131.")
    print("First full-rank deficit bound:", first_final)
    print("Extended full-rank deficit bound:", second_final)


if __name__ == "__main__":
    main()
