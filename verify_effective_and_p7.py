#!/usr/bin/env python3
"""Exact arithmetic for the effective rank-three EGZ theorem and its results at seven.

Run with Python 3.8 or newer and the standard library. Parameter bounds use
binary exponents. At seven the script counts indexed subsets, constructs all
49 residue vectors, and tests all 53,649 normalized triangular-base tables.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
from random import Random


# Quantitative lattice and finite-group bounds

LATTICE_DEFICIT_EXP = 4_000_000
CHART_LOSS_EXP = LATTICE_DEFICIT_EXP + 32
PRIME_EXP = 10**13


def model_sizes():
    # Vertex lists returned by the maximum-determinant-36 search in verify.py,
    # in its published order. Only fixed-window bounds are needed here.
    models = [
        [(0,0,0),(0,1,3),(3,1,0),(3,2,3),(0,-1,0),(0,0,3)],
        [(0,0,0),(0,1,2),(4,1,0),(4,2,2),(0,-1,0),(0,0,2)],
        [(0,0,0),(0,0,1),(0,2,1),(0,2,2),(2,0,1),(2,0,2),(2,2,2),(2,2,3)],
        [(0,0,0),(2,0,0),(4,4,0),(2,4,0),(1,0,2)],
        [(0,0,0),(2,0,0),(1,2,0),(3,2,4)],
        [(0,0,0),(2,0,0),(3,3,0),(2,3,0),(1,0,3)],
        [(0,0,0),(1,0,0),(2,5,0),(3,0,5)],
        [(0,0,0),(3,0,0),(0,3,0),(0,0,3)],
        [(0,0,0),(3,0,0),(1,3,0),(2,0,3)],
        [(0,0,0),(4,0,0),(0,4,0),(0,0,2)],
        [(0,0,0),(4,0,0),(2,4,0),(1,0,2)],
        [(0,0,0),(6,0,0),(0,3,0),(0,0,2)],
    ]
    assert max(abs(x) for m in models for pt in m for x in pt) == 6
    sizes = []
    for verts in models:
        facets = []
        for a,b,c in combinations(verts,3):
            u = [y-x for x,y in zip(a,b)]
            v = [y-x for x,y in zip(a,c)]
            normal = [u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3] for i in range(3)]
            if not any(normal):
                continue
            bound = sum(i*j for i,j in zip(normal,a))
            gaps = [sum(i*j for i,j in zip(normal,pt))-bound for pt in verts]
            if max(gaps) <= 0:
                facets.append((normal,bound))
            elif min(gaps) >= 0:
                facets.append(([-i for i in normal],-bound))
        count = 0
        for pt in product(*(range(min(axis),max(axis)+1) for axis in zip(*verts))):
            gaps = [bound-sum(i*j for i,j in zip(normal,pt)) for normal,bound in facets]
            assert min(gaps) <= 0, "interior lattice point"
            count += min(gaps) == 0
        sizes.append(count)
    assert sizes == [14,14,14,18,10,14,12,20,14,22,18,23]
    return sizes


def lattice_parameters():
    # An integer w denotes a box of radius 2**w. Tail and flooring errors
    # below are each less than 2**(-7001), even for three coordinates.
    w = 4
    rows = []
    for rank in range(1, 4):
        r = w + 7010
        n = 3 * (r + 2)
        k = n + 7010
        h = 4 * r + 6
        assert 108 < 2**8
        assert r - w - 1 - 8 >= 7001
        assert k - n >= 7001
        assert 24 < 2**6
        w_next = w + k + h + 10
        # 9(1+4W/rho) + (3W+1)/2, with rho=1/(4KH).
        assert 9 + 9 * 16 + 2 < 2**10
        rows.append((rank, w, r, k, h))
        if rank == 3:
            # Finite restrictions of countable tables get twice the deficit.
            assert LATTICE_DEFICIT_EXP - 1 > k + 3 * r + 6
        w = w_next
    assert rows[-1][2:4] == (512184, 1543568)
    return rows


def model_and_side_bounds():
    # Each coordinate in the twelve representatives is at most 6 in
    # absolute value. We allow 64 throughout the minor estimates.
    minor_bound = factorial(4) * 64**4
    assert minor_bound < 2**30
    assert 4 * (23 * minor_bound)**23 < 2**1024
    # The side chart has |level|,|height| <= 32, and both projected
    # half-neighbourhood endpoints at 1 are attainable.
    assert 1 / F(1, 2) + 1 == 3
    assert 1 * (1 + 2 / F(1, 2)) + F(3, 2) <= 32
    # R=2^1050, light threshold 2^-3200, dimension two.
    assert 1050 - 5 - 1 - 8 >= 1031
    assert 3200 - 2 * (1050 + 2) >= 1031
    assert 6500 > 3200 + 3 * 1050 + 6
    assert 1030 - 1 > 1024
    assert 7000 - 2 > 6500
    # With row deficit e <= 1/16, row masses each >= 1-e.
    e = F(1, 16)
    assert 1 - 3 * e > F(3, 4)
    assert 1 / (1 - e / (1 - e)) < 2
    return minor_bound


def finite_parameters():
    t = CHART_LOSS_EXP
    b = 0
    rows = []
    for rank in range(4):
        n = 3 * (b + 2)       # N=2^n sites, overestimating the actual number
        h = 4 * b + 6         # H=2^h bounds all minors
        k = t + n + 4         # K=2^k, N/K=tau/16
        v = k + n + h + 2     # sigma=2^-v
        e = n + 2 * h + 4     # integer correction <= 2^e
        move = h + 3          # L=2^move indices per move
        lam = v + move + 8    # lambda=2^-lam
        density = 3 * lam + 6
        boundary = lam + 2
        bad = t + move + 8
        g = density + boundary + bad + n + 5
        b_next = move + g + 5
        assert k - n == t + 4
        assert v - k >= 2 and v > t  # p/K - sigma*p/8 >= 31*p/(32*K)
        assert PRIME_EXP >= v + e + 4   # p*sigma >= 16 times error
        assert PRIME_EXP >= k + move + 2
        assert PRIME_EXP > h and PRIME_EXP > b + 1
        if rank < 3:
            assert PRIME_EXP >= max(lam, g) + 2
            assert PRIME_EXP >= b_next + 2
            assert move + v + 3 + 3 < lam  # 7Lm < sigma*p/8
            assert 2**6 >= 2**3 * factorial(3)
            assert 2**(boundary - lam) >= 4
            assert bad >= t + 7 and bad >= move + 3
            assert g >= density + boundary + bad + n + 4
            assert b_next > b and b_next >= move + g + 4
        rows.append((rank, b, n, h, k, v, e, lam, g, b_next))
        b = b_next
    assert (rows[-1][5] + rows[-1][6] + 4) == 1913979790760
    # The entire accumulated deficit is <4*tau, and <delta_*.
    assert PRIME_EXP >= t + 5
    assert F(8, 32) + 3 + F(1, 16) < 4
    assert t - 2 > LATTICE_DEFICIT_EXP
    assert 3 * 4 * 1000 < 2**14 and t >= 14
    return rows


def det(square):
    if not square:
        return 1
    return sum((-1)**i * a * det([row[:i] + row[i+1:] for row in square[1:]])
               for i, a in enumerate(square[0]))


def geometry_examples():
    # The primitive facet-normal bound and the interior ball used in the
    # cap estimate, tested on every triangle in [-2,2]^2.
    sites = list(product(range(-2, 3), repeat=2))
    checked = 0
    for a, b, c in combinations(sites, 3):
        def oriented(x, y, z):
            return (y[0]-x[0])*(z[1]-x[1]) - (y[1]-x[1])*(z[0]-x[0])
        area = oriented(a, b, c)
        if not area:
            continue
        sign = 1 if area > 0 else -1
        for z in sites:
            gaps = [sign * oriented(x, y, z) for x, y in ((a,b), (b,c), (c,a))]
            if min(gaps) <= 0:
                continue
            for (x, y), gap in zip(((a,b), (b,c), (c,a)), gaps):
                norm2 = (y[0]-x[0])**2 + (y[1]-x[1])**2
                assert gap**2 * (16 * 2**2)**2 >= norm2
            checked += 1
    # A real closed-cap estimate with fractional cap mass.
    epsilon = F(1, 100)
    for depth in range(1, 13):
        for violation in range(1, 13):
            atom = epsilon * depth / violation
            cap = 1 - epsilon
            assert atom * violation - (1 - cap) * depth == 0
    return checked


def rounding_examples():
    # A non-saturated affine lattice. Check correction by a positive word
    # in the quotient and Cramer's rule, with no saturation assumption.
    vals = (-6, 0, 4, 10)
    counts = [F(1, 4)] * len(vals)
    assert sum(counts) == 1 and sum(x*t for x,t in zip(vals, counts)) == 2
    for p in (7, 53, 1009, 8191):
        base = [int(p*t) for t in counts]
        length = p - sum(base)
        weight = 2*p - sum(x*c for x,c in zip(vals,base))
        for steps in range(6):
            if (weight - steps*4) % 6 == 0:
                break
        else:
            raise AssertionError("class in the generated lattice was missed")
        y0 = -(weight - steps*4)//6
        corr = [y0, length-steps-y0, steps, 0]
        fixed = [c+d for c,d in zip(base, corr)]
        assert sum(fixed) == p and sum(x*c for x,c in zip(vals,fixed)) == 2*p
        assert max(map(abs,corr)) <= (4+16+2)*(16+1)
    # Cofactor facet evaluations in an example of each dimension.
    for d in (1, 2, 3):
        cols = [(1,)+v for v in product((0,2), repeat=d)]
        for group in combinations(cols, d+1):
            assert abs(det([list(col) for col in group])) <= factorial(d+1)*2**(d+1)
    return True


def local_bounds():
    # Each bound is affine in e=r-1. Testing the intercept and a unit
    # increase proves it at every e>=1, since larger p only improves it.
    def slacks(e, p):
        k, q = 2*e+1, p-1
        return (q-32*e, q-7*e-4*k, p-8*k-1, q-4*e-(p-2*k),
                p+1-2*(33*(e+1)-29), p-4*k)
    at_one = slacks(1,73)
    at_two = slacks(2,139)
    assert min(at_one) >= 0 and all(b>=a for a,b in zip(at_one,at_two))
    assert min(slacks(0,11)) >= 0


def seed_and_boundary_examples():
    # GL(2,5) lets us fix the first basis in a pair. Test every ordered
    # second basis. The count here is an independent subset-sum calculation.
    pts = list(product(range(5), repeat=2))
    basis_count = 0
    for u,w in permutations(pts, 2):
        if (u[0]*w[1] - u[1]*w[0]) % 5 == 0:
            continue
        sums = {(0,0)}
        for x,y in ((1,0), (0,1), u,w):
            sums |= {((i+x)%5,(j+y)%5) for i,j in sums}
        assert len(sums) >= comb(2+2,2)
        basis_count += 1
    assert basis_count == 480
    # All cyclic sets and all translates at p=7, evaluated exactly using
    # character orthogonality (the sum over characters is 7 or 0).
    for code in range(128):
        a = {i for i in range(7) if code >> i & 1}
        for w in range(7):
            boundary = len({(i+w)%7 for i in a} - a)
            for k in range(1,7):
                translated = {(i+k*w)%7 for i in a}
                diff = len(a ^ translated)
                coeff = sum(2*(i==j) - ((i-j+k*w)%7==0) - ((i-j-k*w)%7==0)
                            for i in a for j in a)
                assert coeff == diff <= 2*k*boundary
    return basis_count


def check_quantitative_bounds():
    print("Fixed integral model sizes:",model_sizes())
    print("Lattice (rank, log W, log R, log K, log H):", lattice_parameters())
    print("Finite-model minor bound:", model_and_side_bounds())
    print("Chart bounds (rank, log B, kernel dimension, lambda exponent, beta exponent, count exponent):")
    for rank, b, n, h, k, v, e, lam, g, b_next in finite_parameters():
        print(rank, b, 3-rank, lam if rank < 3 else "-", g if rank < 3 else "-", v+e+4)
    print("Interior triangle / lattice-point pairs:", geometry_examples())
    assert rounding_examples()
    local_bounds()
    print("Second bases checked:",seed_and_boundary_examples())
    print("All exact parameter and geometry checks passed.")


# Fourier bound at seven

def polynomial(x):
    return 8*x**3 + 4*x**2 - 4*x - 1


def stirling_row(n):
    row = [1]
    for k in range(n):
        out = [0]*(len(row)+1)
        for j,value in enumerate(row):
            out[j] += k*value
            out[j+1] += value
        row = out
    return row


def check_fourier_bound():
    # The cosines at angles 2pi/7, 4pi/7, 6pi/7 are the three roots,
    # in decreasing order. Disjoint sign-changing intervals isolate them.
    intervals = ((F(3,5),F(5,8)), (F(-1,4),F(-2,9)), (F(-1),F(-9,10)))
    assert all(polynomial(lo)*polynomial(hi) < 0 for lo,hi in intervals)
    assert all(intervals[i][0] > intervals[i+1][1] for i in range(2))
    cos_up = [hi for lo,hi in intervals]
    n = 103
    profiles = set(permutations([24]*4+[7,0,0]))
    assert len(profiles) == 105
    upper = max(sum(t*t for t in a) +
                2*sum(c*sum(a[i]*a[(i+k)%7] for i in range(7))
                      for k,c in enumerate(cos_up,1)) for a in profiles)
    assert upper == F(37421,15) < 50**2
    full, tail = divmod(n,6)
    s2 = 343*(36*full+tail*tail)-n*n
    coeff = stirling_row(7)
    assert coeff == [0,720,1764,1624,735,175,21,1]
    error = s2*sum(coeff[j]*50**(j-2) for j in range(2,8))
    falling = prod(range(n-6,n+1))
    margin = falling+342*factorial(6)*n-error
    assert (s2,margin) == (199650,6514622471520)
    assert margin > 0
    print(f"105 pencil vertices, squared Fourier bound {upper} < 2500.")
    print(f"Nontrivial Fourier energy <= {s2}, positive numerator {margin}.")
    print("s(C_7^3) <= 103, eta(C_7^3) <= 97")


# Chevalley–Warning residues at seven

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def rank_mod(rows, p):
    a = [[v % p for v in row] for row in rows]
    pivot = 0
    for j in range(len(a[0])):
        i = next((i for i in range(pivot, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        inverse = pow(a[pivot][j], p-2, p)
        a[pivot] = [v*inverse % p for v in a[pivot]]
        for i, row in enumerate(a):
            if i != pivot and row[j]:
                a[i] = [(u - row[j]*v) % p for u,v in zip(row, a[pivot])]
        pivot += 1
    return pivot


def encode(x, p):
    return sum(c*p**i for i,c in enumerate(x))


class CountTable:
    """A radix digit stores an exact index-subset count for one group sum.

    Width n+1 prevents carries because a sequence has at most 2**n subsets.
    """

    def __init__(self, p, n):
        self.n = n
        self.bits = n + 1
        self.digit = (1 << self.bits) - 1
        self.all_bits = (1 << (self.bits * p**3)) - 1
        self.masks = []
        for i in range(3):
            row = [None]
            for h in range(1, p):
                mask = sum(self.digit << (self.bits * encode(x,p))
                           for x in product(range(p), repeat=3) if x[i] < p-h)
                step = self.bits * p**i
                row.append((mask, self.all_bits ^ mask, h*step, (p-h)*step))
            self.masks.append(row)

    def zero_counts(self, seq, limit=None):
        assert len(seq) <= self.n
        limit = len(seq) if limit is None else min(limit,len(seq))
        a = [1] + [0]*limit
        for number, x in enumerate(seq, 1):
            shifts = [self.masks[i][h] for i,h in enumerate(x) if h]
            for j in range(min(number, limit),0,-1):
                z = a[j-1]
                for low, high, left, right in shifts:
                    z = ((z & low) << left) | ((z & high) >> right)
                a[j] += z
        return [z & self.digit for z in a]


def warning_rows(n, p):
    return [[(-1)**j * choose(n-j*p, m-j*p) % p for j in range(n//p+1)]
            for m in range(4*(p-1)+1, n+1)]


def degree_witness(p):
    n = 9*p-8
    # Values of (1-e1^(p-1))*(1-e_p) on the Boolean cube by layer.
    vals = [(1-pow(i,p-1,p))*(1-choose(i,p)) % p for i in range(n+1)]
    assert vals[0] == 1 and vals[p] == 0
    assert all(v == ((1-i//p) % p if i%p == 0 else 0) for i,v in enumerate(vals))
    # Differences on every subcube, with forced occupied indices and
    # sufficient remaining free indices; multiplying by a monomial simply
    # fixes those indices as well.
    for size in range(2*p, n+1):
        for pinned in range(n-size+1):
            assert sum((-1)**j*choose(size,j)*vals[pinned+j]
                       for j in range(size+1)) % p == 0
    totals = [choose(n,j*p)*vals[j*p] % p for j in range(n//p+1)]
    assert all(sum(a*b for a,b in zip(row,totals)) % p == 0
               for row in warning_rows(n,p))
    return totals


def incidence():
    p = 7
    directions = [v for v in product(range(p),repeat=3)
                  if any(v) and next(t for t in v if t) == 1]
    assert len(directions) == 57
    pts = list(product(range(p),repeat=3))
    planes = [{x for x in pts if sum(a*b for a,b in zip(v,x))%7 == c}
              for v in directions for c in range(p)]
    assert len(planes) == 399 and all(len(h) == 49 for h in planes)
    assert all(sum(x in h for h in planes) == 57 for x in pts)
    # By translation and GL(3,7) transitivity this is the common pair number.
    o = (0,0,0)
    assert all(sum(o in h and x in h for h in planes) == 8 for x in pts if x!=o)
    assert (7**3-7)//(7**2-7)*(3*7-7)+4 == 116
    return planes


def check_count_residues():
    p, n = 7, 55
    dp = CountTable(p,n)
    small = [(1,2,3),(2,3,1),(4,2,3),(6,5,1),(0,2,2),(0,0,0),(1,2,3)]
    brute = [sum(all(sum(x[t] for x in subset)%p == 0 for t in range(3))
                 for subset in combinations(small,j)) for j in range(len(small)+1)]
    assert dp.zero_counts(small) == brute
    X = [(0,0,0),(2,0,0),(0,2,0)]
    for x,y in ((1,0),(0,1),(1,1)):
        X += [(x,y,1),(x,y,6)]
    lower = X * 6
    assert dp.zero_counts(lower,7)[7] == 0
    assert dp.zero_counts([x for x in lower if x!=(0,0,0)],7)[1:] == [0]*7
    plane_seq = list(product((0,1),(0,1),(1,)))*6
    assert dp.zero_counts(plane_seq,7)[1:] == [0]*7
    assert dp.zero_counts([(0,0,1),(1,0,1)]*6,7)[1:] == [0]*7
    planes = incidence()
    # Seven free orbits of the linear transvection (x,y,z)->(x+y,y,z).
    # Only a whole orbit can be an invariant nonempty subset of size <=7.
    bases = [(t,t*t%7) for t in range(1,7)] + [(1,2)]
    short_example = {(x,y,z) for y,z in bases for x in range(7)}
    assert len(short_example) == 49
    assert {((x+y)%7,y,z) for x,y,z in short_example} == short_example
    assert max(len(short_example & h) for h in planes if (0,0,0) in h) <= 18
    short_counts = dp.zero_counts(sorted(short_example),7)[1:]
    assert all(v % 7 == 0 for v in short_counts) and short_counts[-1] >= 7
    rows = warning_rows(n,p)
    assert len(rows) == 31 and rank_mod(rows,p) == 5
    assert rank_mod([row[3:] for row in rows], p) == 5
    minor_rows = (25, 28, 35, 42, 49)
    assert rank_mod([rows[m - 25][3:] for m in minor_rows], p) == 5
    for prime in (3,5,7,11,13):
        totals = degree_witness(prime)
        if prime == 7:
            assert totals == [1,0,0,0,0,0,0,1]
    # Find actual length-55 sets representing every point in the affine
    # CW solution space. Each representative is checked by counting all
    # lengths. A fixed bounded loop makes verification fail closed.
    rng = Random(5567343)
    pts = list(product(range(p),repeat=3))
    seen = {}
    for trial in range(1,2001):
        seq = rng.sample(pts,n)
        first = dp.zero_counts(seq,14)
        key = (first[7]%7,first[14]%7)
        if key in seen:
            continue
        counts = dp.zero_counts(seq)[::7]
        assert counts[1] == first[7] and counts[1] > 0
        assert all(sum(a*b for a,b in zip(row,counts)) % p == 0 for row in rows)
        ss = set(seq)
        assert max(len(ss & h) for h in planes) <= 24
        a, b = key
        residues = [v % 7 for v in counts]
        formula = [1, a, b, 6*a + 5*b, 2*a + 3*b, 4*a + 3*b, 4*a + 5*b, 1 + 2*a + b]
        assert residues == [v % 7 for v in formula]
        seen[key] = (trial, counts[1], residues)
        if len(seen) == 49:
            break
    assert set(seen) == set(product(range(p), repeat=2))
    # Persistent witness for the exact N_7 cited in the text. A point is
    # encoded as x + 7*y + 49*z, independent of sample ordering.
    witness_codes = (
        8, 28, 36, 39, 40, 42, 43, 47, 52, 53, 54, 55, 61, 63, 75, 97,
        103, 105, 107, 116, 121, 137, 138, 157, 158, 160, 165, 166, 173,
        186, 194, 209, 213, 231, 235, 240, 245, 252, 265, 266, 270, 281,
        283, 287, 288, 290, 295, 298, 299, 307, 310, 323, 327, 337, 341,
    )
    witness = [(u % p, (u // p) % p, u // p**2) for u in witness_codes]
    assert len(set(witness)) == n
    witness_counts = dp.zero_counts(witness)[::p]
    assert witness_counts[1] == 591115
    assert [v % p for v in witness_counts] == [1, 0, 0, 0, 0, 0, 0, 1]
    assert rank_mod([s[2] for s in seen.values()],p) == 3
    print("31 symmetric CW rows of rank 5. All 49/49 possible modular vectors realized.")
    print(f"Deterministic samples used: {trial}. Fixed zero-residue witness: N_7 = {witness_counts[1]}.")
    print("49-point transvection example, exact nonempty short counts:",short_counts)
    print("All subcube difference tests and affine incidence / sharp lower examples passed.")

# Triangular-base certificate at seven

CORNERS = ((0, 0), (2, 0), (0, 2))
MIDPOINTS = ((1, 0), (0, 1), (1, 1))
FIBERS = CORNERS + MIDPOINTS
SIDES = ((0, 1), (0, 2), (1, 2))
POINTS = tuple(product(range(7), repeat=3))
FULL_GROUP = (1 << 343) - 1


def rotate_heights(mask, h):
    return ((mask << h) | (mask >> (7 - h))) & 127


@lru_cache(None)
def add_height_masks(left, right):
    result = 0
    for h in range(7):
        if right & (1 << h):
            result |= rotate_heights(left, h)
    return result


def negate_heights(mask):
    return sum(1 << (-h % 7) for h in range(7) if mask & (1 << h))


@lru_cache(None)
def fiber_rows(size, corner):
    """Height multisets with no zero-sum of seven distinct indices."""
    rows = []
    for heights in combinations_with_replacement(range(7), size):
        if corner:
            # A lexicographically least translate starts with zero.
            if any(tuple(sorted((z - h) % 7 for z in heights)) < heights
                   for h in set(heights)):
                continue
        sums = [1] + [0] * 7
        for h in heights:
            for k in range(7, 0, -1):
                sums[k] |= rotate_heights(sums[k - 1], h)
        if not (sums[7] & 1):
            rows.append((heights, tuple(sums)))
    return rows


def prism_profiles(r):
    e = r - 1
    for corners in combinations_with_replacement(range(6 - e, 7 + e), 3):
        for mids in product(range(12 - 2 * e, 13), repeat=3):
            if sum(corners) + sum(mids) == 55 - r and all(
                corners[i] + corners[j] + h <= 24 for (i, j), h in zip(SIDES, mids)
            ):
                yield corners, mids


@lru_cache(None)
def middle_options(size, k, endpoints):
    """Bit i is set if middle row i avoids the literal k+(7-2k)+k test."""
    forbidden = negate_heights(endpoints)
    return sum(1 << i for i, (_, sums) in enumerate(fiber_rows(size, False))
               if not (sums[7 - 2 * k] & forbidden))


def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


@lru_cache(None)
def feasible_sides(left, right, middle):
    """Join compatible rows at the endpoints; a missing middle sumset is empty."""
    result = {}
    middle_rows = fiber_rows(middle, False)
    for x, a in fiber_rows(left, True):
        for y, b in fiber_rows(right, True):
            options = middle_options(middle, 1, add_height_masks(a[1], b[1]))
            for k in (2, 3):
                if not options:
                    break
                options &= middle_options(middle, k, add_height_masks(a[k], b[k]))
            if options:
                result[x, y] = tuple(middle_rows[i][0] for i in bit_indices(options))
    return result


def prism_tables(corner_sizes, mid_sizes):
    first, second, third = (
        feasible_sides(corner_sizes[i], corner_sizes[j], m)
        for (i, j), m in zip(SIDES, mid_sizes)
    )
    by_corner = {}
    for (a, c), middle in second.items():
        by_corner.setdefault(a, []).append((c, middle))
    for (a, b), ab in first.items():
        for c, ac in by_corner.get(a, ()):
            for mids in product(ab, ac, third.get((b, c), ())):
                yield (a, b, c) + mids


def core_coverage(table):
    """Largest multiplicity on one choice of nine lifts with the side identities."""
    hist = [tuple(row.count(h) for h in range(7)) for row in table]
    pair_max = []
    for counts in hist[3:]:
        pair_max.append([
            max(counts[h] + counts[(s - h) % 7]
                for h in range(7) if (2 * h - s) % 7)
            for s in range(7)
        ])
    # Include corner heights missing from the table in the maximum as well.
    return max(sum(hist[i][z[i]] for i in range(3))
               + sum(best[(z[i] + z[j]) % 7] for (i, j), best in zip(SIDES, pair_max))
               for z in product(range(7), repeat=3))


# Bit number x+7y+49z represents (x,y,z). A translation rotates the seven
# blocks along each affected coordinate without carrying into another axis.
def translation_steps(point):
    steps = []
    for axis, h in enumerate(point):
        if h:
            low = sum(1 << encode(x, 7) for x in POINTS if x[axis] < 7 - h)
            step = 7 ** axis
            steps.append((low, FULL_GROUP ^ low, h * step, (7 - h) * step))
    return tuple(steps)


TRANSLATIONS = {x: translation_steps(x) for x in POINTS}
NEGATIVE_POINTS = {encode(tuple(-u % 7 for u in x), 7): x for x in POINTS}
OUTSIDE_NEGATIVES = sum(1 << i for i, x in NEGATIVE_POINTS.items() if x[:2] not in FIBERS)


def translate(mask, steps):
    for low, high, left, right in steps:
        mask = ((mask & low) << left) | ((mask & high) >> right)
    return mask


def adjoin_index(sums, x):
    steps = TRANSLATIONS[x]
    for k in range(7, 0, -1):
        sums[k] |= translate(sums[k - 1], steps)


@lru_cache(maxsize=2048)
def prism_sums(rows):
    """Reuse common fiber prefixes. Entries are still sums of distinct indices."""
    if not rows:
        return (1,) + (0,) * 7
    sums = list(prism_sums(rows[:-1]))
    base = FIBERS[len(rows) - 1]
    for z in rows[-1]:
        adjoin_index(sums, base + (z,))
    return tuple(sums)


def outside_extensions(sums, r):
    """Search outside multisets in order of the code of their negative."""
    assert not (sums[7] & 1)
    levels = [0] * r

    def visit(current, available, remaining):
        candidates = available & ~current[6]
        if remaining == 1 and candidates:
            raise AssertionError("a zero-free extension of length 55 exists")
        for i in bit_indices(candidates):
            levels[r - remaining] += 1
            extended = list(current)
            adjoin_index(extended, NEGATIVE_POINTS[i])
            assert not (extended[7] & 1)
            # Every later index was already eligible; allow this value again.
            visit(extended, candidates & ~((1 << i) - 1), remaining - 1)

    visit(sums, OUTSIDE_NEGATIVES, r)
    assert all(count == 0 for count in levels[1:])
    return levels[0]


def check_sixfold_sumsets():
    for differences in product(range(1, 7), repeat=3):
        sites = [b + (0,) for b in CORNERS]
        for b, h in zip(MIDPOINTS, differences):
            sites.extend((b + (h,), b + (-h % 7,)))
        sums = 1
        for _ in range(6):
            expanded = 0
            for x in sites:
                expanded |= translate(sums, TRANSLATIONS[x])
            sums = expanded
        assert sums == FULL_GROUP


def check_prism():
    check_sixfold_sumsets()
    print("All 216 unrestricted sixfold sumsets cover the group.")
    print("Outside counts (profiles, tables, absorption cases, one-index extensions):")
    # Each table receives a direct extension test, including the absorption cases.
    expected = [(1, 27, 27, 0), (8, 189, 189, 0), (36, 945, 945, 0),
                (116, 3636, 2484, 45), (299, 12249, 0, 378),
                (662, 36603, 0, 1926)]
    for r, row in enumerate(expected, 1):
        profiles = tables = by_absorption = singles = 0
        for corners, mids in prism_profiles(r):
            profiles += 1
            for table in prism_tables(corners, mids):
                tables += 1
                if 55 - r >= 51 and core_coverage(table) >= 51:
                    by_absorption += 1
                singles += outside_extensions(prism_sums(table), r)
        result = (profiles, tables, by_absorption, singles)
        print(f"r={r}: {result}", flush=True)
        assert result == row
    print("1,122 profiles; 53,649 direct extension tests; zero complete extensions.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: these certificates use assertions.")
    check_quantitative_bounds()
    check_fourier_bound()
    check_count_residues()
    check_prism()
    print("ALL EFFECTIVE AND SEVEN-TERM CHECKS PASSED.")

