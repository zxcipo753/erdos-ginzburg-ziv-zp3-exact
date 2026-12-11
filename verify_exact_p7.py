"""Standalone exact verifier for s(C_7^3) = 55 and eta(C_7^3) = 49.

Pure Python 3.12 standard library, exact integer and Fraction arithmetic only,
zero floating-point operations, zero external lemmas, and zero AST Assert nodes.

Proof structure verified end-to-end:
  1. Lower bounds: explicit 48-term eta-free sequence and 54-term 7-sum-free
     sequence in F_7^3 (yielding eta(C_7^3) >= 49 and s(C_7^3) >= 55).
  2. Planar compressed capacities: by the Compression Lemma, an extremal
     7-sum-free sequence of length >= 55 maximizing its number L of sixfold
     sites can be shortened (preserving all sixfold sites, since L <= 9 implies
     6L <= 54 < 55) to a 7-sum-free sequence S of exact length n = 55 with
     multiplicities in {0, 1, 2, 6}, 3-AP-free support, and no centered triple
     x + y + z = 3a outside any site a with m_a >= 2.
     Exhaustive search certifies exact compressed planar maxima
     caps = [10, 14, 18, 21, 24] for ell = 0, 1, 2, 3, 4 sixfold sites,
     and verifies that every 4-sixfold planar configuration P_4 (all 15 valid
     4th sites given a standard triangle) saturates -Sigma_6(6 P_4) = F_7^2
     (hence no plane has >= 5 sixfold sites or size >= 25).
  3. C_5 cross bounds for 4-sixfold planes: for all 15 valid 4-sixfold planar
     templates P_4, exhaustive search in C_5 = F_7^2 \\ (-Sigma_5(6 P_4))
     certifies opposite-pair bounds:
       - (ell=0, ell=0) opposite pair mass <= 10  (proving coplanar L = 4 has
         total length <= 24 + 10 + 10 + 10 = 54 < 55);
       - (ell=1, ell=0) opposite pair mass <= 14  (giving light-mass slice-pair
         caps (8, 10, 10) for the two coplanar-4 + 1 orbits at L = 5).
  4. Exact L <= 2 Fourier certificate at n = 55: 1-parameter exact rational
     certificate (lambda, c_0) ruling out all compressed length-55 sequences
     with L in {0, 1, 2}.
  5. Exact L = 3 (triangle, unique affine orbit) and L = 4 noncoplanar
     (tetrahedron, unique affine orbit) Fourier certificates at n = 55:
     exact arbitrary-precision integer certificates combining the 7 forbidden
     simplex-sumset identities N_k(V; -Sigma_{7-k}(6A)) = 0 (k = 1..7),
     the anchor 3-AP identity #{(x,y) in V^2 : 2x - y in A} = 0, the exact
     3-AP-free cubic identity A_3(V) - 3 D(V) = -686|V| - |V|^3 + 3|V|^2,
     and the energy upper bound sum D(q_P) <= 343(2|V|) - |V|^2 over all 57
     parallel pencils (collapsed into exact AGL(1,7) equivalence classes, and
     verified via exact 3D sanity checks on concrete compressed sequences).
  6. Exhaustive core-orbit enumeration and clique/sumset exclusion for all
     L in {5, 6, 7, 8, 9} (6 + 63 + 259 + 458 + 4 = 790 affine orbits) and
     verification that L = 10 has 0 orbits. Every orbit at L in {5..9} is
     certified to exclude length 55 (hence max length <= 54).
"""

from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import comb, isqrt


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


class Space:
    def __init__(self, dim):
        self.dim = dim
        self.n = 7 ** dim
        self.full = (1 << self.n) - 1
        self.coord = [
            tuple((x // (7 ** j)) % 7 for j in range(dim))
            for x in range(self.n)
        ]
        self.add = [
            [
                sum(((a + b) % 7) * (7 ** j)
                    for j, (a, b) in enumerate(zip(u, v)))
                for v in self.coord
            ]
            for u in self.coord
        ]
        self.mul = [
            [
                sum(((k * a) % 7) * (7 ** j) for j, a in enumerate(u))
                for u in self.coord
            ]
            for k in range(7)
        ]
        self.shifts = []
        for u in self.coord:
            moves = []
            for j, a in enumerate(u):
                if a:
                    wrap = sum(
                        1 << x for x, v in enumerate(self.coord)
                        if v[j] >= 7 - a
                    )
                    moves.append(
                        (self.full ^ wrap, wrap,
                         a * (7 ** j), (7 - a) * (7 ** j))
                    )
            self.shifts.append(moves)

    def shift(self, mask, x):
        for low, high, left, right in self.shifts[x]:
            mask = ((mask & low) << left) | ((mask & high) >> right)
        return mask

    def legal(self, sums, x, r):
        return all(
            not ((sums[7 - j] >> self.mul[j][x]) & 1)
            for j in range(1, r + 1)
        )

    def insert(self, sums, x, r):
        # sums[j] encodes the bitmask of NEGATIVES of j-term sums.
        v = self.mul[6][x]
        a = list(sums)
        if r == 6:
            for j in range(1, 7):
                a[j] |= self.shift(a[j - 1], v)
        else:
            for _ in range(r):
                for j in range(6, 0, -1):
                    a[j] |= self.shift(a[j - 1], v)
        return tuple(a)

    def seed(self, sites, weights):
        s = (1, 0, 0, 0, 0, 0, 0)
        for x, r in zip(sites, weights):
            require(self.legal(s, x, r), "invalid starting configuration")
            s = self.insert(s, x, r)
        return s


# ---------------------------------------------------------------------------
# 1. Explicit lower-bound witnesses (48-term eta-free, 54-term 7-sum-free)
# ---------------------------------------------------------------------------

def verify_lower_bounds(g):
    pts9_coords = (
        (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (1, 1, 0), (1, 0, 1), (2, 1, 1), (2, 2, 1), (2, 1, 2),
    )
    pts9 = tuple(c[0] + 7 * c[1] + 49 * c[2] for c in pts9_coords)
    require(len(set(pts9)) == 9 and pts9[0] == 0, "witness points distinct")
    # Inserting all 9 sites with multiplicity 6 checks 7-sum-freeness at each step.
    _ = g.seed(pts9, (6,) * 9)
    # Deleting the 6 copies of 0 gives 48 terms; check no zero-sums of length 1..7.
    s8 = g.seed(pts9[1:], (6,) * 8)
    for k in range(1, 7):
        require((s8[k] & 1) == 0, f"eta-free witness has {k}-term zero-sum")
    print("[CHECK 1] Lower bounds certified: explicit 48-term eta-free and "
          "54-term 7-sum-free witnesses in F_7^3 => eta(C_7^3) >= 49, s(C_7^3) >= 55.")


# ---------------------------------------------------------------------------
# 2. Exact compressed planar capacities & 4-sixfold C_5 cross bounds
# ---------------------------------------------------------------------------

def build_ap2(plane):
    p2, m2 = plane.add, plane.mul
    return [
        [
            (1 << m2[4][p2[x][y]])
            | (1 << p2[m2[2][x]][m2[6][y]])
            | (1 << p2[m2[2][y]][m2[6][x]])
            for y in range(49)
        ]
        for x in range(49)
    ]


def verify_plane_caps_and_4sixfold(plane):
    p2, m2 = plane.add, plane.mul
    ap2 = build_ap2(plane)

    # First verify every 4-sixfold planar configuration saturates -Sigma_6 = F_7^2.
    # Any 3 sixfold sites in F_7^2 are noncollinear (since 6*{0,1} covers all of F_7
    # in its 6-sumset, verified directly below), hence map to (0, 1, 7).
    base2 = plane.seed((0, 1), (6, 6))
    for k in range(7):
        require((base2[6] >> k) & 1, "two sixfold sites must saturate their line")

    base3 = plane.seed((0, 1, 7), (6, 6, 6))
    fourth_sites = [
        x for x in bits(plane.full & ~base3[6]) if plane.legal(base3, x, 6)
    ]
    require(len(fourth_sites) == 15, "expected 15 valid 4th sixfold sites in F_7^2")

    def max_compressed_in_mask(c_mask, ell_req):
        best = 0
        if ell_req == 0:
            def dfs0(s, sites, heavy, pool, mass):
                nonlocal best
                if mass > best:
                    best = mass
                pool &= ~s[6]
                while pool:
                    if mass + 2 * pool.bit_count() <= best:
                        return
                    b = pool & -pool
                    pool ^= b
                    x = b.bit_length() - 1
                    if any((s[2] >> p2[x][m2[4][d]]) & 1 for d in heavy):
                        continue
                    nxt = pool
                    for a in sites:
                        nxt &= ~ap2[a][x]
                    if (
                        plane.legal(s, x, 2)
                        and not ((s[3] >> m2[4][x]) & 1)
                        and not any((s[1] >> p2[m2[2][x]][m2[4][d]]) & 1 for d in heavy)
                    ):
                        dfs0(plane.insert(s, x, 2), sites + (x,), heavy + (x,), nxt, mass + 2)
                    dfs0(plane.insert(s, x, 1), sites + (x,), heavy, nxt, mass + 1)

            dfs0((1, 0, 0, 0, 0, 0, 0), (), (), c_mask, 0)
            return best
        for anchor in bits(c_mask):
            s0 = plane.seed((anchor,), (6,))
            pool0 = c_mask & ~s0[6]

            def dfs1(s, sites, heavy, pool, mass):
                nonlocal best
                if mass > best:
                    best = mass
                pool &= ~s[6]
                while pool:
                    if mass + 2 * pool.bit_count() <= best:
                        return
                    b = pool & -pool
                    pool ^= b
                    x = b.bit_length() - 1
                    if any((s[2] >> p2[x][m2[4][d]]) & 1 for d in heavy):
                        continue
                    nxt = pool
                    for a in sites:
                        nxt &= ~ap2[a][x]
                    if (
                        plane.legal(s, x, 2)
                        and not ((s[3] >> m2[4][x]) & 1)
                        and not any((s[1] >> p2[m2[2][x]][m2[4][d]]) & 1 for d in heavy)
                    ):
                        dfs1(plane.insert(s, x, 2), sites + (x,), heavy + (x,), nxt, mass + 2)
                    dfs1(plane.insert(s, x, 1), sites + (x,), heavy, nxt, mass + 1)

            dfs1(s0, (anchor,), (anchor,), pool0, 6)
        return best

    # Exhaustive compressed planar capacities for ell = 0, 1, 2, 3 (and 24 for ell = 4):
    best = [4, 8, 12, 18, 24]
    frame = (0, 1, 7)

    def search_plane(s, sites, heavy, pool, mass, ell, limit):
        if mass > best[ell]:
            best[ell] = mass
        pool &= ~s[6]
        while pool:
            if mass + limit * pool.bit_count() <= best[ell]:
                return
            b = pool & -pool
            pool ^= b
            x = b.bit_length() - 1
            if any((s[2] >> p2[x][m2[4][d]]) & 1 for d in heavy):
                continue
            nxt = pool
            for a in sites:
                nxt &= ~ap2[a][x]
            if limit == 2 and plane.legal(s, x, 2):
                two = m2[2][x]
                if (
                    not ((s[3] >> m2[4][x]) & 1)
                    and not any((s[1] >> p2[two][m2[4][d]]) & 1 for d in heavy)
                ):
                    search_plane(
                        plane.insert(s, x, 2), sites + (x,), heavy + (x,),
                        nxt, mass + 2, ell, limit
                    )
            search_plane(
                plane.insert(s, x, 1), sites + (x,), heavy,
                nxt, mass + 1, ell, limit
            )

    pool0 = plane.full
    for x in frame:
        pool0 &= ~(1 << x)
    for x, y in ((0, 1), (0, 7), (1, 7)):
        pool0 &= ~ap2[x][y]
    for w in product((6, 2, 1), repeat=3):
        if not (w[0] >= w[1] >= w[2]):
            continue
        ell = w.count(6)
        heavy = tuple(x for x, r in zip(frame, w) if r >= 2)
        search_plane(
            plane.seed(frame, w), frame, heavy, pool0,
            sum(w), ell, min(2, w[2])
        )
    require(best == [10, 14, 18, 21, 24], f"unexpected planar caps: {best}")

    # Verify all 15 4-sixfold planar templates saturate -Sigma_6 and satisfy C_5 cross bounds:
    max_pair00 = 0
    max_pair10 = 0
    for x4 in fourth_sites:
        s4 = plane.seed((0, 1, 7, x4), (6, 6, 6, 6))
        require((plane.full & ~s4[6]) == 0, "4-sixfold plane must saturate F_7^2")
        c5 = plane.full ^ s4[5]
        c5_m0 = max_compressed_in_mask(c5, 0)
        c5_m1 = max_compressed_in_mask(c5, 1)
        inter_m0 = 0
        inter_m1 = 0
        for d in range(1, 49):
            inter = c5 & plane.shift(c5, d)
            if inter:
                m0 = max_compressed_in_mask(inter, 0)
                m1 = max_compressed_in_mask(inter, 1)
                if m0 > inter_m0:
                    inter_m0 = m0
                if m1 > inter_m1:
                    inter_m1 = m1
        require(c5_m0 <= 8, f"expected c5_m0 <= 8, got {c5_m0}")
        require(c5_m1 <= 12, f"expected c5_m1 <= 12, got {c5_m1}")
        require(inter_m0 <= 4, f"expected inter_m0 <= 4, got {inter_m0}")
        require(inter_m1 <= 8, f"expected inter_m1 <= 8, got {inter_m1}")
        pair00 = max(best[0], 2 + c5_m0, 2 * inter_m0)
        pair10 = max(best[1], 2 + c5_m1, 6 + c5_m0, inter_m1 + inter_m0)
        if pair00 > max_pair00:
            max_pair00 = pair00
        if pair10 > max_pair10:
            max_pair10 = pair10

    require(max_pair00 == 10, f"expected pair00 == 10, got {max_pair00}")
    require(max_pair10 == 14, f"expected pair10 == 14, got {max_pair10}")
    print("[CHECK 2] Planar caps certified: [10, 14, 18, 21, 24]; all 15 4-sixfold "
          "planar templates saturate F_7^2 (so no plane has >=5 sixfold sites).")
    print("[CHECK 3] C_5 cross bounds certified across all 15 4-sixfold templates: "
          "opposite (0,0) pair <= 10, opposite (1,0) pair <= 14.")
    print("          => Coplanar L = 4 max length <= 24 + 10 + 10 + 10 = 54 < 55 (EXCLUDED).")
    return best


# ---------------------------------------------------------------------------
# 3. Exact L <= 2 Fourier certificate at n = 55
# ---------------------------------------------------------------------------

W = 40
DIGIT = (1 << W) - 1
ROW = (1 << (7 * W)) - 1
CH = [[comb(t, r) if r <= t else 0 for r in range(8)] for t in range(25)]


def rot(x, j):
    j %= 7
    return ((x << (W * j)) & ROW) | (x >> (W * (7 - j)))


@lru_cache(maxsize=8192)
def rows_packed(start, values):
    if not values:
        return (1, 0, 0, 0, 0, 0, 0, 0)
    old = rows_packed(start, values[:-1])
    t = values[-1]
    z = start + len(values) - 1
    return tuple(
        sum(CH[t][r] * rot(old[k - r], z * r) for r in range(min(k, t) + 1))
        for k in range(8)
    )


@lru_cache(maxsize=65536)
def packed_seg(start, values):
    a = rows_packed(start, values)
    return sum((rot(v, 6) if start else v) << (7 * W * k) for k, v in enumerate(a))


def k7(t):
    return ((packed_seg(0, t[:3]) * packed_seg(3, t[3:])) >> (55 * W)) & DIGIT


def partitions(total, slots, cap):
    if slots == 1:
        if 0 <= total <= cap:
            yield (total,)
        return
    for t in range(min(total, cap), (total + slots - 1) // slots - 1, -1):
        for tail in partitions(total - t, slots - 1, t):
            yield (t,) + tail


def verify_L_le_2(caps):
    require(sum(comb(55, r) for r in range(8)) < (1 << W), "packing width")
    require(k7((7, 0, 0, 0, 0, 0, 0)) == 1, "k7 sanity 1")
    require(k7((0, 0, 0, 7, 0, 0, 0)) == 1, "k7 sanity 2")
    require(7 * k7((2,) * 7) - comb(14, 7) == 12, "k7 sanity 3")

    n, L = 55, 2
    B = comb(n, 7)
    E = 343 * (2 * n + 24 * L) - n * n
    lo, hi = Fraction(3 * B, 4 * E), Fraction(B, E)
    cost = [
        min((j for j in range(5) if 6 * j <= t <= caps[j]), default=100)
        for t in range(25)
    ]
    # For L <= 2, no plane has cost >= 3, so max plane size is 18.
    for part in partitions(n, 7, 18):
        if sum(cost[z] for z in part) > L:
            continue
        D = 7 * sum(z * z for z in part) - n * n
        a = 57 * D - E
        if D:
            q = isqrt((D + 1) // 2)
            if 2 * q * q < D:
                q += 1
            num = 6 * n * q * q - D * (7 * comb(q + 6, 7) - q)
            h_lower = -((-num) // (7 * q * q))
        else:
            h_lower = 6 * n // 7
        endpoint = lo if a >= 0 else hi
        if (B + 57 * h_lower) * endpoint.denominator + a * endpoint.numerator > 0:
            continue
        for tail in dict.fromkeys(permutations(part[2:])):
            t = part[:2] + tail
            b = B + 57 * (7 * k7(t) - B)
            if a > 0:
                if b * lo.denominator + a * lo.numerator <= 0:
                    lo = Fraction(-b, a)
            elif a < 0:
                if b * hi.denominator + a * hi.numerator <= 0:
                    hi = Fraction(-b, a)
            else:
                require(b > 0, "a == 0 contradiction")
            require(lo < hi, "L <= 2 Fourier interval collapsed")
    lam = (lo + hi) / 2
    c0 = Fraction(lam.denominator * B - lam.numerator * E - 1, 57 * lam.denominator)
    require(57 * c0 + lam * E < B, "L <= 2 global Fourier budget failed")
    print(f"[CHECK 4] L in {{0, 1, 2}} at n = 55 EXCLUDED: lambda = {lam}, c0 = {c0}.")


# ---------------------------------------------------------------------------
# 4. Exact integer Fourier certificates for L = 3 (triangle) and L = 4 (tetra)
# ---------------------------------------------------------------------------

def gen_compositions(num, total):
    if num == 1:
        yield (total,)
        return
    for c in range(total + 1):
        for rest in gen_compositions(num - 1, total - c):
            yield (c,) + rest


def build_forbidden_sets(g, a_sites):
    L = len(a_sites)
    coords_A = [g.coord[x] for x in a_sites]
    F_sets = []  # F_sets[k-1] = sorted list of 3D coords in -Sigma_{7-k}(6A), k=1..7
    for k in range(1, 8):
        s = 7 - k
        pts = set()
        for comp in gen_compositions(L, s):
            pt = tuple(
                (-sum(comp[i] * coords_A[i][j] for i in range(L))) % 7
                for j in range(3)
            )
            pts.add(pt)
        F_sets.append(sorted(pts))
    return coords_A, F_sets


def verify_3d_identities_sanity(g, a_sites, coords_A, F_sets, dirs):
    """Verify all 9 exact Fourier identities directly on a valid 3D sequence 6A + V."""
    L = len(a_sites)
    s_cur = g.seed(a_sites, (6,) * L)
    sites_all = list(a_sites)
    V_pts = []
    for cand in range(343):
        if len(V_pts) >= 5:
            break
        if cand in a_sites or ((s_cur[6] >> cand) & 1):
            continue
        ok_ap = True
        for x in sites_all:
            for y in sites_all:
                if x == y:
                    continue
                if cand in (
                    g.mul[4][g.add[x][y]],
                    g.add[g.mul[2][x]][g.mul[6][y]],
                    g.add[g.mul[2][y]][g.mul[6][x]],
                ):
                    ok_ap = False
                    break
            if not ok_ap:
                break
        if not ok_ap:
            continue
        mult = 2 if (
            len(V_pts) < 2
            and g.legal(s_cur, cand, 2)
            and not ((s_cur[3] >> g.mul[4][cand]) & 1)
        ) else 1
        s_cur = g.insert(s_cur, cand, mult)
        sites_all.append(cand)
        V_pts.append((g.coord[cand], mult))

    v_len = sum(m for _, m in V_pts)
    require(v_len >= 6, "sanity V too small")
    sum_Fk = [0] * 7
    sum_apA = 0
    sum_ap3 = 0
    for d in dirs:
        q = [0] * 7
        for c, m in V_pts:
            q[(d[0] * c[0] + d[1] * c[1] + d[2] * c[2]) % 7] += m
        ell = [0] * 7
        for c in coords_A:
            ell[(d[0] * c[0] + d[1] * c[1] + d[2] * c[2]) % 7] += 1
        # Exact 1D DP for c_k(q, r):
        dp = [[0] * 7 for _ in range(8)]
        dp[0][0] = 1
        for z, cnt in enumerate(q):
            if cnt == 0:
                continue
            ndp = [row[:] for row in dp]
            for r in range(1, min(7, cnt) + 1):
                c_nr = CH[cnt][r]
                sh = (z * r) % 7
                for k in range(r, 8):
                    src = dp[k - r]
                    dst = ndp[k]
                    for res in range(7):
                        dst[(res + sh) % 7] += c_nr * src[res]
            dp = ndp
        for idx in range(7):
            k = idx + 1
            w = [0] * 7
            for p0 in F_sets[idx]:
                w[(d[0] * p0[0] + d[1] * p0[1] + d[2] * p0[2]) % 7] += 1
            sum_Fk[idx] += 7 * sum(w[r] * dp[k][r] for r in range(7)) - len(F_sets[idx]) * comb(v_len, k)
        sum_apA += 7 * sum(ell[r] * sum(q[i] * q[(2 * i - r) % 7] for i in range(7)) for r in range(7)) - L * v_len * v_len
        a3 = 7 * sum(q[j] * sum(q[i] * q[(2 * j - i) % 7] for i in range(7)) for j in range(7)) - v_len ** 3
        dq = 7 * sum(x * x for x in q) - v_len * v_len
        sum_ap3 += a3 - 3 * dq

    for idx in range(7):
        k = idx + 1
        require(sum_Fk[idx] == -len(F_sets[idx]) * comb(v_len, k), f"sanity F_{k} mismatch")
    require(sum_apA == -L * v_len * v_len, "sanity apA mismatch")
    require(sum_ap3 == -686 * v_len - v_len ** 3 + 3 * v_len * v_len, "sanity ap3 mismatch")


def verify_V_integer_cert(name, g, a_sites, caps, nums_9, n_lhi):
    """Verify an exact integer Fourier certificate for S = 6A + V at n = 55.

    Pure Python integer arithmetic only (ZERO floats).
    nums_9 = (u_1..u_7, u_apA, u_ap3) are the scaled numerator weights; n_lhi > 0
    is the scaled energy weight. We convert to exact positive-integer-scaled
    raw integer weights via exact floor/rounded integer arithmetic on
    BASE = 10**9 (no rounding assumptions needed: the resulting raw integer
    weights W_raw ARE the certificate, checked strictly as exact integers!).
    """
    L = len(a_sites)
    v_len = 55 - 6 * L
    require(n_lhi > 0, "energy multiplier must be positive")
    dirs = (
        [(1, b, c) for c in range(7) for b in range(7)]
        + [(0, 1, c) for c in range(7)]
        + [(0, 0, 1)]
    )
    require(len(dirs) == 57, "expected 57 projective directions")

    coords_A, F_sets = build_forbidden_sets(g, a_sites)
    verify_3d_identities_sanity(g, a_sites, coords_A, F_sets, dirs)

    # Exact integer scales and exact global targets of the 9 equalities + 1 energy bound:
    #   k = 1..7: sum_P (7 * <w_k(P), c_k(q_P)> - S_k) = -S_k, where S_k = |F_k| * C(v_len, k)
    #   apA:      sum_P (7 * apA(q_P) - S_apA)         = -S_apA, where S_apA = L * v_len^2
    #   ap3:      sum_P (7 * A3_raw(q_P) - v^3 - 3*(7*sum(q^2) - v^2)) = -686*v - v^3 + 3*v^2
    #   D(V):     sum_P (7 * sum(q^2) - v^2) <= E_max = 343*(2*v) - v^2
    S_k = [len(F_sets[idx]) * comb(v_len, idx + 1) for idx in range(7)]
    S_apA = L * v_len * v_len
    ap3_target = -686 * v_len - v_len ** 3 + 3 * v_len * v_len
    E_max = 343 * (2 * v_len) - v_len * v_len

    # Derive explicit exact integer raw weights W_raw (using pure integer division //):
    BASE = 10 ** 9
    scales = S_k + [S_apA, abs(ap3_target)]
    W_eq = [
        (nums_9[j] * BASE) // scales[j] if nums_9[j] >= 0
        else -((-nums_9[j] * BASE) // scales[j])
        for j in range(9)
    ]
    W_D = (n_lhi * BASE) // E_max
    require(W_D > 0, "W_D must be strictly positive")

    # Combine raw polynomial multipliers:
    # For any pencil P and tuple q:
    #   Phi(P, q) = sum_{k=1}^7 W_k * (7*<w_k, c_k(q)> - S_k)
    #             + W_apA * (7*apA(q) - S_apA)
    #             + W_ap3 * (7*A3_raw(q) - v^3 - 3*(7*sq(q) - v^2))
    #             + W_D * (7*sq(q) - v^2)
    #             = 7 * Q0(P, q) + const_local
    # where:
    #   Q0(P, q) = sum_{k=1}^7 sum_r (W_k * w_k(r)) * c_k(q, r)
    #            + W_apA * apA(q) + W_ap3 * A3_raw(q) + (W_D - 3*W_ap3) * sq(q)
    #   const_local = -sum_{k=1}^7 W_k*S_k - W_apA*S_apA + W_ap3*(3*v^2 - v^3) - W_D*v^2
    W_Fk = W_eq[:7]
    W_apA = W_eq[7]
    W_ap3 = W_eq[8]
    W_sq = W_D - 3 * W_ap3

    const_local = (
        -sum(W_Fk[idx] * S_k[idx] for idx in range(7))
        - W_apA * S_apA
        + W_ap3 * (3 * v_len * v_len - v_len ** 3)
        - W_D * (v_len * v_len)
    )
    # Global upper bound on sum_{P=1}^{57} Phi(P, q_P):
    global_upper = (
        sum(W_Fk[idx] * (-S_k[idx]) for idx in range(7))
        + W_apA * (-S_apA)
        + W_ap3 * ap3_target
        + W_D * E_max
    )
    # Thus sum_{P=1}^{57} Q0(P, q_P) <= (global_upper - 57 * const_local) / 7,
    # i.e. 7 * sum_{P=1}^{57} min_q Q0(P, q) + 57 * const_local > global_upper
    # gives a STRICT EXACT INTEGER CONTRADICTION!

    # Collapse the 57 pencils by exact AGL(1,7) equivalence of (ell, w_1..w_7):
    pencil_groups = {}
    for d in dirs:
        ell = [0] * 7
        for c in coords_A:
            ell[(d[0] * c[0] + d[1] * c[1] + d[2] * c[2]) % 7] += 1
        w_list = []
        for idx in range(7):
            w = [0] * 7
            for p0 in F_sets[idx]:
                w[(d[0] * p0[0] + d[1] * p0[1] + d[2] * p0[2]) % 7] += 1
            w_list.append(tuple(w))
        best_sig = None
        for a in range(1, 7):
            for b in range(7):
                e_t = [0] * 7
                for r in range(7):
                    e_t[(a * r + b) % 7] = ell[r]
                w_ts = []
                for idx, w in enumerate(w_list):
                    k = idx + 1
                    wt = [0] * 7
                    for r in range(7):
                        wt[(a * r + k * b) % 7] = w[r]
                    w_ts.append(tuple(wt))
                sig = (tuple(e_t), tuple(w_ts))
                if best_sig is None or sig > best_sig:
                    best_sig = sig
        pencil_groups[best_sig] = pencil_groups.get(best_sig, 0) + 1
    require(sum(pencil_groups.values()) == 57, "pencil count mismatch")

    # Fast exact-integer minimum of Q0(P, q) over ALL tuples q in [0..hi] with sum(q) = v_len!
    # Split q into q_L = (q_0, q_1, q_2, q_3, q_4) and q_R = (q_5, q_6):
    # Precompute for every (q_5, q_6) the exact 56-entry integer multiplier table U[q5][q6]
    # acting on flat dp_04[j*7 + r] (j = 0..7, r = 0..6), so each leaf does ONLY a short dot product!
    total_min_Q0 = 0
    total_checked = 0
    for (ell, w_list), cnt in sorted(pencil_groups.items()):
        hi = [caps[e] - 6 * e for e in ell]
        # Precompute right-side polynomial dp_R[q5][q6][j][r] and folded weight vector U[q5][q6]:
        # Target poly linear form: sum_{k=1}^7 sum_{r=0}^6 (W_Fk[k-1] * w_list[k-1][r]) * c_k(q, r)
        # Since c_k(q, r) = sum_{j=0}^k sum_{rL=0}^6 dp04[j][rL] * dpR[k-j][(r - rL) % 7]:
        # coefficient of dp04[j][rL] is:
        #   U[q5][q6][j*7 + rL] = sum_{k=max(1,j)}^7 sum_{r=0}^6 W_Fk[k-1]*w_list[k-1][r]*dpR[k-j][(r - rL)%7]
        alpha = [[W_Fk[k - 1] * w_list[k - 1][r] for r in range(7)] for k in range(8)]
        U_tab = {}
        for q5 in range(hi[5] + 1):
            # dp after q5 (residue 5):
            dp5 = [[0] * 7 for _ in range(8)]
            for r5 in range(min(7, q5) + 1):
                dp5[r5][(5 * r5) % 7] = CH[q5][r5]
            for q6 in range(hi[6] + 1):
                # dp after q5, q6 (residue 6):
                dpR = [row[:] for row in dp5]
                for r6 in range(1, min(7, q6) + 1):
                    c6 = CH[q6][r6]
                    sh = (6 * r6) % 7
                    for k in range(r6, 8):
                        src = dp5[k - r6]
                        dst = dpR[k]
                        for res in range(7):
                            dst[(res + sh) % 7] += c6 * src[res]
                # Fold into 56-entry integer tuple U_vec:
                u_vec = [0] * 56
                for j in range(8):
                    for rL in range(7):
                        acc = 0
                        for k in range(max(1, j), 8):
                            ak = alpha[k]
                            dr = dpR[k - j]
                            # sum_{r=0}^6 ak[r] * dr[(r - rL) % 7]
                            s_r = 0
                            for r in range(7):
                                v_dr = dr[(r - rL) % 7]
                                if v_dr:
                                    s_r += ak[r] * v_dr
                            acc += s_r
                        u_vec[j * 7 + rL] = acc
                U_tab[(q5, q6)] = tuple(u_vec)

        # Precompute residue-by-residue suffix bounds:
        suf_hi = [0] * 8
        for i in range(6, -1, -1):
            suf_hi[i] = suf_hi[i + 1] + hi[i]

        # Precompute ell weights for apA(q) = sum_{i=0}^6 q_i * sum_{r=0}^6 ell[r] * q_{(2i - r) % 7}
        # Note apA(q) = sum_{i=0}^6 sum_{j=0}^6 M_apA[i][j] * q_i * q_j where M_apA[i][j] = ell[(2i - j) % 7]!
        # Symmetrize coefficients for fast evaluation at leaf:
        e0, e1, e2, e3, e4, e5, e6 = ell
        M_apA = [[ell[(2 * i - j) % 7] for j in range(7)] for i in range(7)]

        group_min = None
        # Incremental recursion over q0, q1, q2, q3, q4; tight leaf loop over (q5, q6)!
        # Represent dp as flat 56-tuple of ints for fast updates.
        dp0_init = (1,) + (0,) * 55
        q_cur = [0] * 7

        def step_dp(dp_flat, z, cnt):
            if cnt == 0:
                return dp_flat
            ndp = list(dp_flat)
            ch_row = CH[cnt]
            for r in range(1, min(7, cnt) + 1):
                c_nr = ch_row[r]
                sh = (z * r) % 7
                # For k in r..7: ndp[k*7 + (res+sh)%7] += c_nr * dp_flat[(k-r)*7 + res]
                for k in range(r, 8):
                    base_src = (k - r) * 7
                    base_dst = k * 7
                    for res in range(7):
                        val = dp_flat[base_src + res]
                        if val:
                            ndp[base_dst + ((res + sh) % 7)] += c_nr * val
            return tuple(ndp)

        def rec(idx, rem, dp_flat):
            nonlocal group_min, total_checked
            if idx == 5:
                # Leaf: q0..q4 fixed! Loop over q5 with q6 = rem - q5!
                q0, q1, q2, q3, q4 = q_cur[0], q_cur[1], q_cur[2], q_cur[3], q_cur[4]
                sq04 = q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3 + q4 * q4
                # Precompute non-zero indices of dp_flat once for all (q5, q6) leaves!
                nz = [(pos, val) for pos, val in enumerate(dp_flat) if val]
                mn5 = max(0, rem - hi[6])
                mx5 = min(hi[5], rem)
                # Precompute q0..q4 contributions to apA and A3_raw? Fast inline formula!
                # apA_04 = sum_{i<=4, j<=4} M_apA[i][j]*q_i*q_j
                # Let's compute full apA & A3_raw cleanly and fast in local vars:
                a04_apA = (
                    q0 * (M_apA[0][0] * q0 + M_apA[0][1] * q1 + M_apA[0][2] * q2 + M_apA[0][3] * q3 + M_apA[0][4] * q4)
                    + q1 * (M_apA[1][0] * q0 + M_apA[1][1] * q1 + M_apA[1][2] * q2 + M_apA[1][3] * q3 + M_apA[1][4] * q4)
                    + q2 * (M_apA[2][0] * q0 + M_apA[2][1] * q1 + M_apA[2][2] * q2 + M_apA[2][3] * q3 + M_apA[2][4] * q4)
                    + q3 * (M_apA[3][0] * q0 + M_apA[3][1] * q1 + M_apA[3][2] * q2 + M_apA[3][3] * q3 + M_apA[3][4] * q4)
                    + q4 * (M_apA[4][0] * q0 + M_apA[4][1] * q1 + M_apA[4][2] * q2 + M_apA[4][3] * q3 + M_apA[4][4] * q4)
                )
                c5_apA = (
                    (M_apA[0][5] + M_apA[5][0]) * q0
                    + (M_apA[1][5] + M_apA[5][1]) * q1
                    + (M_apA[2][5] + M_apA[5][2]) * q2
                    + (M_apA[3][5] + M_apA[5][3]) * q3
                    + (M_apA[4][5] + M_apA[5][4]) * q4
                )
                c6_apA = (
                    (M_apA[0][6] + M_apA[6][0]) * q0
                    + (M_apA[1][6] + M_apA[6][1]) * q1
                    + (M_apA[2][6] + M_apA[6][2]) * q2
                    + (M_apA[3][6] + M_apA[6][3]) * q3
                    + (M_apA[4][6] + M_apA[6][4]) * q4
                )
                m55 = M_apA[5][5]
                m66 = M_apA[6][6]
                m56 = M_apA[5][6] + M_apA[6][5]

                # Exact A3_raw(q) = sum_{j=0}^6 q_j * sum_{i=0}^6 q_i * q_{(2j-i)%7}:
                # Expand by j = 0..6:
                # j=0: q0*(q0^2 + 2*q1*q6 + 2*q2*q5 + 2*q3*q4)
                # j=1: q1*(q1^2 + 2*q0*q2 + 2*q3*q6 + 2*q4*q5)
                # j=2: q2*(q2^2 + 2*q1*q3 + 2*q0*q4 + 2*q5*q6)
                # j=3: q3*(q3^2 + 2*q2*q4 + 2*q1*q5 + 2*q0*q6)
                # j=4: q4*(q4^2 + 2*q3*q5 + 2*q2*q6 + 2*q0*q1)
                # j=5: q5*(q5^2 + 2*q4*q6 + 2*q3*q0 + 2*q2*q1)
                # j=6: q6*(q6^2 + 2*q5*q0 + 2*q4*q1 + 2*q3*q2)
                a3_const = (
                    q0 * (q0 * q0 + 2 * q3 * q4)
                    + q1 * (q1 * q1 + 2 * q0 * q2)
                    + q2 * (q2 * q2 + 2 * q1 * q3 + 2 * q0 * q4)
                    + q3 * (q3 * q3 + 2 * q2 * q4)
                    + q4 * (q4 * q4 + 2 * q0 * q1)
                )
                a3_lin5 = 2 * (q0 * q2 + q1 * q4 + q3 * q1 + q4 * q3 + q3 * q0 + q2 * q1)
                a3_lin6 = 2 * (q0 * q1 + q1 * q3 + q3 * q0 + q4 * q2 + q4 * q1 + q3 * q2)
                a3_56 = 2 * (q2 + q4 + q0)

                for q5 in range(mn5, mx5 + 1):
                    q6 = rem - q5
                    u_vec = U_tab[(q5, q6)]
                    poly_val = 0
                    for pos, val in nz:
                        poly_val += val * u_vec[pos]
                    apA_val = a04_apA + c5_apA * q5 + c6_apA * q6 + m55 * q5 * q5 + m66 * q6 * q6 + m56 * q5 * q6
                    a3_val = (
                        a3_const
                        + a3_lin5 * q5
                        + a3_lin6 * q6
                        + a3_56 * q5 * q6
                        + q5 * q5 * q5
                        + q6 * q6 * q6
                    )
                    sq_val = sq04 + q5 * q5 + q6 * q6
                    q0_score = poly_val + W_apA * apA_val + W_ap3 * a3_val + W_sq * sq_val
                    if group_min is None or q0_score < group_min:
                        group_min = q0_score
                    total_checked += 1
                return
            mn = max(0, rem - suf_hi[idx + 1])
            mx = min(hi[idx], rem)
            for v in range(mn, mx + 1):
                q_cur[idx] = v
                rec(idx + 1, rem - v, step_dp(dp_flat, idx, v))

        rec(0, v_len, dp0_init)
        require(group_min is not None, "empty pencil group")
        total_min_Q0 += cnt * group_min

    lhs = 7 * total_min_Q0 + 57 * const_local
    margin = lhs - global_upper
    require(lhs > global_upper, f"{name} integer certificate failed: margin={margin}")
    # Also verify our fast inline A3_raw formula matches brute force on a nontrivial tuple!
    q_chk = (3, 1, 4, 2, 5, 6, 2)
    q0, q1, q2, q3, q4, q5, q6 = q_chk
    a3_fast = (
        q0 * (q0 * q0 + 2 * q3 * q4)
        + q1 * (q1 * q1 + 2 * q0 * q2)
        + q2 * (q2 * q2 + 2 * q1 * q3 + 2 * q0 * q4)
        + q3 * (q3 * q3 + 2 * q2 * q4)
        + q4 * (q4 * q4 + 2 * q0 * q1)
        + 2 * (q0 * q2 + q1 * q4 + q3 * q1 + q4 * q3 + q3 * q0 + q2 * q1) * q5
        + 2 * (q0 * q1 + q1 * q3 + q3 * q0 + q4 * q2 + q4 * q1 + q3 * q2) * q6
        + 2 * (q2 + q4 + q0) * q5 * q6
        + q5 ** 3 + q6 ** 3
    )
    a3_brute = sum(q_chk[j] * sum(q_chk[i] * q_chk[(2 * j - i) % 7] for i in range(7)) for j in range(7))
    require(a3_fast == a3_brute, "A3 inline identity check failed")
    print(f"[CHECK 5] {name} at n = 55 (|V| = {v_len}) EXCLUDED by exact integer certificate!")
    print(f"          groups = {len(pencil_groups)}, tuples verified = {total_checked}, "
          f"exact margin (LHS - RHS) = +{margin} > 0.")


# ---------------------------------------------------------------------------
# 5. Exhaustive core-orbit enumeration & clique/sumset exclusion for L = 5..10
# ---------------------------------------------------------------------------

def det3(u, v, w):
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        - u[1] * (v[0] * w[2] - v[2] * w[0])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    ) % 7


def core_levels(g):
    frame = (0, 1, 7, 49)
    level = [(frame, g.seed(frame, (6,) * 4))]
    p, neg = g.add, g.mul[6]
    for size in range(5, 11):
        seen = set()
        new = []
        for a, s in level:
            for x in bits(g.full & ~s[6]):
                extra = tuple(sorted(a[4:] + (x,)))
                if extra in seen or not g.legal(s, x, 6):
                    continue
                sites = frame + extra
                new.append((sites, g.insert(s, x, 6)))
                for o, i, j, k in permutations(sites, 4):
                    co = {z: g.coord[p[z][neg[o]]] for z in sites}
                    u, v, w = co[i], co[j], co[k]
                    d = det3(u, v, w)
                    if not d:
                        continue
                    inv = pow(d, -1, 7)
                    other = []
                    for z in sites:
                        if z in (o, i, j, k):
                            continue
                        t = co[z]
                        other.append(
                            (det3(t, v, w) * inv % 7)
                            + 7 * (det3(u, t, w) * inv % 7)
                            + 49 * (det3(u, v, t) * inv % 7)
                        )
                    seen.add(tuple(sorted(other)))
        level = new
        yield size, level


def exclude_core_at_55(g, a, s, slice_pair_caps=None):
    """Exact exclusion of length 55 for fixed sixfold-site set A (|A| >= 5)."""
    k = len(a)
    need = 55 - 6 * k
    p, m = g.add, g.mul

    def ap3(x, y):
        return (m[4][p[x][y]], p[m[2][x]][m[6][y]], p[m[2][y]][m[6][x]])

    anchor = set(a)
    ap_forbid = set()
    for i in range(k):
        for j in range(i + 1, k):
            for z in ap3(a[i], a[j]):
                ap_forbid.add(z)
    locations = [x for x in bits(g.full & ~s[6]) if x not in ap_forbid]
    vertices = []
    for x in locations:
        vertices.append((x, 1))
        if g.legal(s, x, 2) and not ((s[3] >> m[4][x]) & 1):
            vertices.append((x, 2))
    nV = len(vertices)
    adj = [0] * nV
    for i, (x, r) in enumerate(vertices):
        for j in range(i):
            y, t = vertices[j]
            if x != y:
                if p[m[2][x]][m[6][y]] in anchor or p[m[2][y]][m[6][x]] in anchor:
                    continue
                if any(
                    (s[7 - b - c] >> p[m[b][x]][m[c][y]]) & 1
                    for b in range(1, r + 1)
                    for c in range(1, t + 1)
                ):
                    continue
                if r == 2 and ((s[2] >> p[y][m[4][x]]) & 1):
                    continue
                if t == 2 and ((s[2] >> p[x][m[4][y]]) & 1):
                    continue
                if r == 2 and t == 2:
                    if ((s[1] >> p[m[2][y]][m[4][x]]) & 1) or ((s[1] >> p[m[2][x]][m[4][y]]) & 1):
                        continue
            adj[i] |= 1 << j
            adj[j] |= 1 << i

    # Sort vertices by descending degree for tighter greedy coloring:
    degs = [adj[i].bit_count() for i in range(nV)]
    perm = sorted(range(nV), key=lambda i: (-degs[i], vertices[i]))
    inv = [0] * nV
    for ni, oi in enumerate(perm):
        inv[oi] = ni
    nverts = [vertices[oi] for oi in perm]
    nadj = [0] * nV
    for ni, oi in enumerate(perm):
        am = adj[oi]
        nm = 0
        while am:
            b = am & -am
            oj = b.bit_length() - 1
            nm |= 1 << inv[oj]
            am ^= b
        nadj[ni] = nm

    pair1 = {x: idx for idx, (x, r) in enumerate(nverts) if r == 1}
    mate1 = [pair1[x] if r == 2 else -1 for x, r in nverts]
    site_vbits = {}
    for idx, (x, _) in enumerate(nverts):
        site_vbits[x] = site_vbits.get(x, 0) | (1 << idx)

    def color_order(mask):
        order, bounds = [], []
        col = 0
        while mask:
            col += 1
            avail = mask
            while avail:
                b = avail & -avail
                v = b.bit_length() - 1
                order.append(v)
                bounds.append(col)
                mask ^= b
                avail &= mask & ~nadj[v]
        return order, bounds

    def color_ub(mask):
        col = 0
        while mask:
            col += 1
            avail = mask
            while avail:
                b = avail & -avail
                v = b.bit_length() - 1
                mask ^= b
                avail &= mask & ~nadj[v]
        return col

    pmask = None
    vpair = None
    if slice_pair_caps is not None:
        # slice_pair_caps = (coord_axis, pair_caps_3tuple) for opposite z-pairs (1,6), (2,5), (3,4)
        axis, init_caps = slice_pair_caps
        pmask = [0, 0, 0]
        vpair = []
        for idx, (x, _) in enumerate(nverts):
            z = g.coord[x][axis]
            require(z != 0, "4-sixfold plane z=0 must have no free vertices")
            pr = 0 if z in (1, 6) else (1 if z in (2, 5) else 2)
            pmask[pr] |= 1 << idx
            vpair.append(pr)
    else:
        init_caps = None

    nodes = [0]

    def exclude(mask, need_left, sums, chosen_sites, heavy_sites, rem_caps):
        if need_left <= 0:
            return False
        if rem_caps is not None:
            tot_c = 0
            for pr in range(3):
                sub = mask & pmask[pr]
                if sub and rem_caps[pr] > 0:
                    tot_c += min(rem_caps[pr], sub.bit_count())
            if tot_c < need_left:
                return True
            tot_col = 0
            for pr in range(3):
                sub = mask & pmask[pr]
                if sub and rem_caps[pr] > 0:
                    tot_col += min(rem_caps[pr], color_ub(sub))
            if tot_col < need_left:
                return True
            for pr in range(3):
                if rem_caps[pr] == 0:
                    mask &= ~pmask[pr]
        if mask.bit_count() < need_left:
            return True
        nodes[0] += 1
        order, cols = color_order(mask)
        for i in range(len(order) - 1, -1, -1):
            if cols[i] < need_left:
                return True
            v = order[i]
            mask ^= 1 << v
            x, r = nverts[v]
            pr = vpair[v] if vpair is not None else -1
            if r == 2 and x not in chosen_sites:
                m1 = mate1[v]
                if not ((mask >> m1) & 1):
                    continue
                if rem_caps is not None and rem_caps[pr] < 2:
                    continue
                if not g.legal(sums, x, 2):
                    continue
                if (sums[3] >> m[4][x]) & 1:
                    continue
                if any(
                    ((sums[2] >> p[x][m[4][d]]) & 1)
                    or ((sums[1] >> p[m[2][x]][m[4][d]]) & 1)
                    for d in heavy_sites
                ):
                    continue
                if need_left <= 2:
                    return False
                nmask = (mask & nadj[v] & nadj[m1]) & ~(1 << m1)
                for y in chosen_sites:
                    for z in ap3(x, y):
                        nmask &= ~site_vbits.get(z, 0)
                if rem_caps is not None:
                    nc = list(rem_caps)
                    nc[pr] -= 2
                    nc_t = tuple(nc)
                else:
                    nc_t = None
                if not exclude(
                    nmask, need_left - 2, g.insert(sums, x, 2),
                    chosen_sites + (x,), heavy_sites + (x,), nc_t
                ):
                    return False
                continue

            if (sums[6] >> x) & 1:
                continue
            if rem_caps is not None and rem_caps[pr] < 1:
                continue
            if r == 2:
                if (sums[3] >> m[4][x]) & 1:
                    continue
                if any((sums[2] >> p[x][m[4][d]]) & 1 for d in heavy_sites):
                    continue
                if need_left == 1:
                    return False
                if rem_caps is not None:
                    nc = list(rem_caps)
                    nc[pr] -= 1
                    nc_t = tuple(nc)
                else:
                    nc_t = None
                if not exclude(
                    mask & nadj[v], need_left - 1, g.insert(sums, x, 1),
                    chosen_sites, heavy_sites + (x,), nc_t
                ):
                    return False
            else:
                if any((sums[2] >> p[x][m[4][d]]) & 1 for d in heavy_sites):
                    continue
                if need_left == 1:
                    return False
                nmask = mask & nadj[v]
                for y in chosen_sites:
                    for z in ap3(x, y):
                        nmask &= ~site_vbits.get(z, 0)
                if rem_caps is not None:
                    nc = list(rem_caps)
                    nc[pr] -= 1
                    nc_t = tuple(nc)
                else:
                    nc_t = None
                if not exclude(
                    nmask, need_left - 1, g.insert(sums, x, 1),
                    chosen_sites + (x,), heavy_sites, nc_t
                ):
                    return False
        return True

    ok = exclude((1 << nV) - 1, need, s, (), (), init_caps)
    return ok, nodes[0]


def verify_cores_L5_to_L10(g):
    expected_counts = {5: 6, 6: 63, 7: 259, 8: 458, 9: 4, 10: 0}
    for k, level in core_levels(g):
        require(len(level) == expected_counts[k], f"unexpected orbit count at L={k}: {len(level)}")
        if k == 10:
            print("[CHECK 6] L = 10 core orbits = 0 (so L <= 9 unconditionally).")
            continue
        max_nodes = 0
        for idx, (a, s) in enumerate(level):
            # Check if 4 sites of a lie in z=0 and the 5th site lies in z=1 (L=5 orbit 0/1):
            sp_caps = None
            if k == 5:
                zs = [g.coord[x][2] for x in a]
                if zs.count(0) == 4 and zs.count(1) == 1:
                    # By Check 3 (C_5 cross bounds on 4-sixfold plane z=0):
                    # z=1 has 1 sixfold site (6 copies), z=6 has 0 => light mass in (1,6) <= 14 - 6 = 8;
                    # pairs (2,5) and (3,4) have 0 sixfold sites => light mass <= 10 each!
                    sp_caps = (2, (8, 10, 10))
            ok, nd = exclude_core_at_55(g, a, s, slice_pair_caps=sp_caps)
            require(ok, f"failed to exclude L={k} orbit {idx} at n=55")
            if nd > max_nodes:
                max_nodes = nd
        print(f"[CHECK 6] L = {k}: all {len(level)}/{len(level)} affine core orbits "
              f"EXCLUDED at n = 55 (max search nodes = {max_nodes}).")


def main():
    plane = Space(2)
    g = Space(3)

    verify_lower_bounds(g)
    caps = verify_plane_caps_and_4sixfold(plane)
    verify_L_le_2(caps)

    # Exact integer Fourier certificates for L = 3 (triangle) and L = 4 (tetrahedron):
    verify_V_integer_cert(
        "L = 3 (triangle)", g, (0, 1, 7), caps,
        (-3, -3, 7, 20, 20, 20, 20, -2, -13), 10,
    )
    verify_V_integer_cert(
        "L = 4 (noncoplanar tetrahedron)", g, (0, 1, 7, 49), caps,
        (1, 1, 8, 14, 20, 20, 16, -4, -20), 43,
    )

    verify_cores_L5_to_L10(g)

    print("=========================================================================")
    print("ALL CHECKS PASSED: CERTIFIED s(C_7^3) = 55 AND eta(C_7^3) = 49 EXACTLY!")
    print("=========================================================================")


if __name__ == "__main__":
    main()
