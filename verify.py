#!/usr/bin/env python3
"""
Standalone pure-Python verification suite (stdlib only, exact integer/rational arithmetic) for:
  "Exact Erdős–Ginzburg–Ziv and Short Zero-Sum Constants of Z_p^3 for Large Primes"

Verifies:
  1. Exhaustive generation of all 12 bounded maximal hollow integral 3-polytopes of
     Averkov–Krümpelmann–Weltge (7 tetrahedra, 2 quadrangular pyramids, 2 triangular
     prisms, 1 parallelepiped; max det 36) and fail-closed verification that all 42
     admissible 9-point configurations project onto D = 2*Delta_2 cap Z^2 (0 non-prism witnesses).
  2. Planar capacitated test on 2,133 non-D half-integer configurations.
  3. Exhaustive multi-outlier deficit absorption checks in F_5^3 (all 16 height triples,
     55 deficit vectors each) and F_7^3 (Case A and Case B, 220 deficit vectors each).
  4. Exact rational zonotope/lattice witness checks, gain-3/2 absorption tests, and
     partial-replacement counterexample check.
"""
from itertools import combinations, permutations, product, count
from math import gcd
from functools import reduce
from fractions import Fraction

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b):
    x, y, z = a; r, s, t = b
    return (y * t - z * s, z * r - x * t, x * s - y * r)
def gc(a): return reduce(gcd, a, 0)
def det2(a, b): return a[0] * b[1] - a[1] * b[0]
def det3(a, b, c): return dot(a, cross(b, c))
def turn(p, q, r): return det2(sub(q, p), sub(r, p))

def xgcd(a, b):
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t

def hull2(S):
    L = sorted(set(S))
    if len(L) <= 1: return L
    def half(l):
        h = []
        for p in l:
            while len(h) >= 2 and turn(h[-2], h[-1], p) <= 0:
                h.pop()
            h.append(p)
        return h
    return half(L)[:-1] + half(L[::-1])[:-1]

def edges(H): return list(zip(H, H[1:] + H[:1]))

def Ds(L):
    L = set(L)
    ans = []
    for p, q, r in combinations(sorted(L), 3):
        u, v = sub(q, p), sub(r, p)
        if abs(det2(u, v)) != 4 or any(i % 2 for i in u + v): continue
        D = {p, q, r}
        for a, b in combinations((p, q, r), 2):
            D.add(tuple((i + j) // 2 for i, j in zip(a, b)))
        ans.append(D)
    return ans

def plane_test():
    L = [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,2)]
    lines = {tuple(k for k, s in enumerate(L) if turn(p, q, s) == 0)
             for p, q in combinations(L, 2)}
    Dlist = Ds(L)
    checked = 0
    for m in product(range(5), repeat=len(L)):
        if sum(m) <= 16 or any(sum(m[k] for k in l) > 8 for l in lines):
            continue
        T = [p for p, n in zip(L, m) if n]
        if any(set(T) <= D for D in Dlist): continue
        cand = [(2*x, 2*y) for (x, y), n in zip(L, m) if n >= 2]
        cand += [(a+c, b+d) for (a, b), (c, d) in combinations(T, 2)]
        H = hull2(cand)
        assert len(H) >= 3 and any(
            all(turn(a, b, (2*x, 2*y)) > 0 for a, b in edges(H))
            for x in range(3) for y in range(3)), (L, m)
        checked += 1
    print(f"planar sample passed ({checked} non-D configurations checked)!", flush=True)

# Exact 3D convex hull facets (n, d) such that dot(n, x) >= d for all x in P
def facets_3d(V):
    V = list(set(V))
    # Find all supporting planes spanned by 3 noncollinear vertices
    seen = set()
    facets = []
    for a, b, c in combinations(V, 3):
        n = cross(sub(b, a), sub(c, a))
        if n == (0, 0, 0): continue
        g = gc(n)
        n = tuple(x // g for x in n)
        d = dot(n, a)
        vals = [dot(n, p) - d for p in V]
        mn, mx = min(vals), max(vals)
        if mn < 0 and mx > 0: continue
        if mn < 0:
            n = tuple(-x for x in n)
            d = -d
        if (n, d) not in seen:
            seen.add((n, d))
            # verify facet has >= 3 noncollinear points (automatic)
            facets.append((n, d))
    return facets

def integral_points_3d(V, facets=None):
    if facets is None: facets = facets_3d(V)
    xs = [p[0] for p in V]; ys = [p[1] for p in V]; zs = [p[2] for p in V]
    pts = []
    for x in range(min(xs), max(xs) + 1):
        for y in range(min(ys), max(ys) + 1):
            for z in range(min(zs), max(zs) + 1):
                if all(n[0]*x + n[1]*y + n[2]*z >= d for n, d in facets):
                    pts.append((x, y, z))
    return pts

def inv3_int(M):
    # M is 3x3 list of cols [c0, c1, c2]; return adjugate matrix (rows) and det
    c0, c1, c2 = M
    d = det3(c0, c1, c2)
    r0 = cross(c1, c2)
    r1 = cross(c2, c0)
    r2 = cross(c0, c1)
    # r_i . c_j = d * delta_ij
    return (r0, r1, r2), d

def equiv(A, B):
    if len(A) != len(B): return False
    a = A[0]
    for t in combinations(A[1:], 3):
        M = [sub(x, a) for x in t]
        d = det3(*M)
        if d != 0: break
    adj, d = inv3_int(M)
    ad = abs(d)
    Bset = set(B)
    for perm in permutations(B, 4):
        b, *rest = perm
        N = [sub(x, b) for x in rest]
        if abs(det3(*N)) != ad: continue
        # G = N * M^-1 = (N * adj) / d, where N has cols N[0], N[1], N[2]
        # Row i of G is (sum_k N[k][i] * adj[k][j]) / d
        ok = True
        G = [[0]*3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                num = N[0][i]*adj[0][j] + N[1][i]*adj[1][j] + N[2][i]*adj[2][j]
                if num % d != 0:
                    ok = False; break
                G[i][j] = num // d
            if not ok: break
        if not ok: continue
        if all(tuple(G[i][0]*(x[0]-a[0]) + G[i][1]*(x[1]-a[1]) + G[i][2]*(x[2]-a[2]) + b[i]
                     for i in range(3)) in Bset for x in A):
            return True
    return False

def addmax(A, bank):
    A = [tuple(map(int, p)) for p in A]
    if any(equiv(A, B) for B in bank): return
    hs = facets_3d(A)
    pts = integral_points_3d(A, hs)
    # Check hollow: no interior point
    if any(all(dot(n, p) > d for n, d in hs) for p in pts): return
    # Check maximal: every facet has an integral point tight ONLY on that facet
    seen = set()
    for p in pts:
        ids = [k for k, (n, d) in enumerate(hs) if dot(n, p) == d]
        if len(ids) == 1: seen.add(ids[0])
    if len(seen) == len(hs):
        bank.append(A)

def models():
    bank = []
    tri = [(0,0),(1,0),(0,1)]
    addmax([(3*x, x-y+z, 3*z) for x, y in tri for z in (0,1)], bank)
    addmax([(4*x, x-y+z, 2*z) for x, y in tri for z in (0,1)], bank)
    addmax([(2*x, 2*y, x+y+z) for x, y, z in product((0,1), repeat=3)], bank)
    assert len(bank) == 3, len(bank)
    for n in count(1):
        for f in range(2, n + 1):
            if n % f: continue
            for d in range(1, n // f + 1):
                if n % (f * d): continue
                a = n // (f * d)
                for b in range(d):
                    u, v = (a, 0), (b, d)
                    bases = [[(0, 0), u, v]]
                    for h in range(1, d + 1):
                        for g in range(b * h // d + 1, b * h // d + a + 1):
                            s = d * g - b * h
                            if s <= a * d and s + a * h > a * d:
                                bases.append([(0, 0), u, (g, h), v])
                    for B in bases:
                        ed = edges(B)
                        if sum(det2(p, q) for p, q in ed) + 2 <= sum(gc(sub(p, q)) for p, q in ed):
                            continue
                        C = [(x, y, 0) for x, y in B]
                        for c, e in product(range(f), repeat=2):
                            top = (c, e, f)
                            if any(gc(cross(sub(q, p), sub(top, p))) + 2 <=
                                   gc(sub(q, p)) + gc(sub(top, p)) + gc(sub(top, q))
                                   for p, q in edges(C)):
                                continue
                            addmax(C + [top], bank)
        if len(bank) == 12:
            print(f"Found all 12 maximal hollow 3-polytopes at max det n={n}!", flush=True)
            return bank
        assert len(bank) < 12

def primitive(v):
    g = gc(v)
    v = tuple(x // g for x in v)
    return v if next(x for x in v if x) > 0 else tuple(-x for x in v)

def prism_masks(L):
    masks = set()
    for u in {primitive(sub(p, q)) for p, q in combinations(L, 2)}:
        x, y, z = u
        if x == y == 0:
            B = [p[:2] for p in L]
        else:
            g, s, t = xgcd(x, y)
            B = [(dot((-y // g, x // g, 0), p), dot((-s * z, -t * z, g), p)) for p in L]
        for D in Ds(B):
            m = sum(1 << i for i, p in enumerate(B) if p in D)
            if m.bit_count() >= 9: masks.add(m)
    return masks

def search(K):
    L = integral_points_3d(K)
    M = prism_masks(L)
    bad = [set() for _ in L]
    def forbid(t): bad[t[-1]].add(sum(1 << i for i in t[:-1]))
    planes = set()
    zero = (0, 0, 0)
    for i, j, k in combinations(range(len(L)), 3):
        n = cross(sub(L[j], L[i]), sub(L[k], L[i]))
        if n == zero:
            forbid((i, j, k))
        else:
            planes.add(tuple(h for h, p in enumerate(L) if dot(sub(p, L[i]), n) == 0))
    for pl in planes:
        for a, b, c, d in combinations(pl, 4):
            i, j, k, l = [L[t] for t in (a, b, c, d)]
            if all(cross(sub(t, i), sub(v, u)) != zero
                   for t, u, v in ((j, k, l), (k, j, l), (l, j, k))):
                forbid((a, b, c, d))
        for t in combinations(pl, 5): forbid(t)
    count_9 = [0]
    def visit(start, S, need):
        if need == 0:
            count_9[0] += 1
            if not any(S & m == S for m in M):
                return [p for i, p in enumerate(L) if (S >> i) & 1]
            return None
        for j in range(start, len(L) - need + 1):
            if any(S & t == t for t in bad[j]): continue
            w = visit(j + 1, S | (1 << j), need - 1)
            if w is not None: return w
        return None
    w = visit(0, 0, 9)
    return w, len(L), count_9[0]

def run_local_deficit_checks():
    def comps(n, k):
        if k == 1:
            yield (n,)
        else:
            for i in range(n + 1):
                for tail in comps(n - i, k - 1):
                    yield (i,) + tail

    def check_prime(p, triples):
        q = p - 1
        G = list(product(range(p), repeat=3))
        def ix(a): return a[0] + p * a[1] + p * p * a[2]
        def neg(a): return tuple(-i % p for i in a)
        def add(a, b): return tuple((i + j) % p for i, j in zip(a, b))
        ALL = (1 << (p ** 3)) - 1
        low = {(i, h): sum(1 << ix(a) for a in G if a[i] < p - h)
               for i in range(3) for h in range(1, p)}
        def shift(b, x):
            for i, h in enumerate(x):
                if h:
                    mask = low[i, h]
                    step = p ** i
                    b = ((b & mask) << (h * step)) | ((b & (ALL ^ mask)) >> ((p - h) * step))
            return b

        for d13, d23 in triples:
            X = [(0, 0, 0), (2, 0, 0), (0, 2, 0)]
            for u, v, d in [(1, 0, 1), (0, 1, d13), (1, 1, d23)]:
                X += [(u, v, d), (u, v, (-d) % p)]
            outside = [a for a in G if a not in X]
            ni = {a: ix(neg(a)) for a in G}
            total_deltas = 0
            for R in range(1, (p + 1) // 2 + 1):
                for delta in comps(R - 1, 9):
                    total_deltas += 1
                    dp = [1] + [0] * p
                    for x, de in zip(X, delta):
                        for _ in range(q - de):
                            for k in range(p, 0, -1):
                                dp[k] |= shift(dp[k - 1], x)
                    assert not (dp[p] & 1)
                    hard = [a for a in outside if not (dp[q] >> ni[a]) & 1]
                    def rec(start, prefix, subs):
                        if len(prefix) == R:
                            raise AssertionError((p, X, delta, prefix))
                        for j in range(start, len(hard)):
                            a = hard[j]
                            extra = [(k + 1, add(s, a)) for k, s in subs]
                            if any((dp[p - k] >> ni[s]) & 1 for k, s in extra):
                                continue
                            rec(j, prefix + [a], subs + extra)
                    rec(0, [], [(0, (0, 0, 0))])
        print(f"Local deficit-absorption check PASSED for p={p} ({len(triples)} height triples, {total_deltas} deficit vectors each)!", flush=True)

    check_prime(5, list(product(range(1, 5), repeat=2)))
    check_prime(7, [(1, 1), (1, 2)])

def run_zonotope_checks():
    from fractions import Fraction as F
    def zdet(cols):
        n = len(cols)
        if n == 0: return 1
        if n == 1: return cols[0][0]
        if n == 2:
            a, b = cols
            return a[0]*b[1] - a[1]*b[0]
        return sum((-1)**i * c[0] * zdet([a[1:] for j, a in enumerate(cols) if j != i])
                   for i, c in enumerate(cols) if c[0])
    def znormal(cols, r):
        return tuple((-1)**i * zdet([a[:i] + a[i+1:] for a in cols]) for i in range(r))
    def projected_columns(T):
        h = [(1,) + tuple(x) for x in T]
        for r in range(min(len(T), len(h[0])), 0, -1):
            for rr in combinations(range(1, len(h[0])), r - 1):
                rows = (0,) + rr
                c = [tuple(v[i] for i in rows) for v in h]
                if any(zdet(z) for z in combinations(c, r)):
                    return rows, c
        raise AssertionError
    def test_T(T, caps):
        if sum(caps) <= 1: return None
        rows, c = projected_columns(T)
        r = len(rows)
        idx = reduce(gcd, (abs(zdet(z)) for z in combinations(c, r)), 0)
        dirs = set()
        for z in combinations(c, r - 1):
            a = znormal(z, r)
            g = reduce(gcd, map(abs, a), 0)
            if g:
                a = tuple(v // g for v in a)
                if next(v for v in a if v) < 0: a = tuple(-v for v in a)
                dirs.add(a)
        tests = []
        for a in dirs:
            v = [dot(a, b) for b in c]
            lo = sum(k * m for k, m in zip(v, caps) if k < 0)
            hi = sum(k * m for k, m in zip(v, caps) if k > 0)
            tests.append((a, lo, hi))
        ranges = [range(min(b[j] for b in c), 1 + max(b[j] for b in c)) for j in range(1, r)]
        for q in product(*ranges):
            y = (1,) + q
            if not all(lo < dot(a, y) < hi for a, lo, hi in tests): continue
            if all(zdet(list(z) + [y]) % idx == 0 for z in combinations(c, r - 1)):
                return rows, y
        return None
    def witness(table):
        pts = [x for x in table if table[x] > 0]
        for k in range(1, len(pts) + 1):
            for T in combinations(pts, k):
                v = test_T(T, [table[x] for x in T])
                if v is not None: return T, v
        return None
    def prism(corners=(0, 0, 0), spans=(2, 2, 2)):
        xy = [(0, 0), (2, 0), (0, 2)]
        X = [xy[i] + (corners[i],) for i in range(3)]
        for (i, j), h in zip([(0, 1), (0, 2), (1, 2)], spans):
            s = corners[i] + corners[j]
            assert h > 0 and (s - h) % 2 == 0
            q = tuple((a + b) // 2 for a, b in zip(xy[i], xy[j]))
            X.extend([q + ((s - h) // 2,), q + ((s + h) // 2,)])
        return X
    def experiment(X, deleted, m, W, theta, other=F(1)):
        assert W not in X
        tab = dict.fromkeys(X, other)
        tab[X[deleted]] = m
        tab[W] = theta
        return witness(tab)

    X = prism()
    i = X.index((1, 0, 1))
    assert test_T(((1, 0, -1), (1, 0, 3)), [F(1), F(99, 100)]) is None
    assert experiment(X, i, F(0), (1, 0, 3), F(99, 100)) is not None
    assert experiment(X, i, F(0), (1, 0, 3), F(1, 1000)) is None
    for Y in (X, prism((0, 0, 1), (2, 1, 1)), prism((0, 2, 0), (6, 2, 4))):
        for j in (0, 3, 8):
            for W in ((-1, 0, 0), (1, -1, 0), (3, 2, 4)):
                assert experiment(Y, j, F(1, 2), W, F(49, 100)) is not None
    W, R = (-1, 2, 0), (0, 1, 0)
    assert witness({W: F(3, 5), R: F(1, 20), (2, -1, 0): F(2, 5), (2, 0, 0): F(1, 20), (2, 0, 1): F(1, 20)}) is None
    assert witness({W: F(3, 5), R: F(1, 20), (1, 0, 0): F(1)}) is not None
    print("Exact zonotope/lattice witness and gain-absorption checks PASSED!", flush=True)

if __name__ == "__main__":
    print("=== 1. Planar capacitated check ===")
    plane_test()
    print("\n=== 2. Exhaustive 12 AKW maximal hollow 3-polytopes certificate ===")
    ms = models()
    assert sorted(map(len, ms)) == [4]*7 + [5]*2 + [6]*2 + [8]
    stats = [search(K) for K in ms]
    for idx, (K, (w, npts, c9)) in enumerate(zip(ms, stats), 1):
        print(f"  Model #{idx:2d} (|V|={len(K)}, |L|={npts:2d}, valid 9-sets={c9:2d}): nonprism witness = {w}")
    assert all(w is None for w, _, _ in stats)
    assert sum(c9 for _, _, c9 in stats) == 42
    H_max = max(npts for _, npts, _ in stats)
    assert H_max == 23
    print(f"FAIL-CLOSED 12-MODEL CERTIFICATE PASSED: 12 models, max |K cap Z^3| = {H_max}, 42/42 valid 9-sets are D-prisms!")
    print("\n=== 3. Exact zonotope/lattice witness checks ===")
    run_zonotope_checks()
    print("\n=== 4. Local finite-field deficit-absorption checks ===")
    run_local_deficit_checks()
    print("\nALL VERIFICATION CHECKS PASSED!")
