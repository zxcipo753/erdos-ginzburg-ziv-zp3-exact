#!/usr/bin/env python3
"""Standalone exact verifier for the effective threshold p >= 2^962 and p = 7 results.

Checks:
1. Exact rational parameters for the sharp common gap 1/8, open uniform lattice
   stability window delta < 1/8 (gain >= 2, C = 1), simultaneous chart +
   correction coset, justified rank-2 width reset, and prime threshold p >= 2^962.
2. Exact p = 7 occupancy budget (at most 9 large sites of multiplicity >= 4;
   all four planar bounds 19, 20, 22, 23 for 0, 1, 2, 3 large sites proved from
   scratch), signed pencil-trace Fourier bound s(C_7^3) <= 92 and eta(C_7^3) <= 86,
   and exhaustive 48/55 triangular-base closure (r = 7 outside terms).
3. Exhaustive r = 1..6 (49..54 inside terms) triangular-base table counts (53,649
   tables, all 216 sixfold sumsets), plus all 49 Chevalley-Warning count residue
   vectors at length 55, degree obstruction, and 49-point transvection example.

Uses only the Python standard library and explicit RuntimeError checks (zero
assert statements), so execution is identical under `python3 -I -B` and `python3 -O`.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, isqrt, prod
from random import Random


def guard(cond, msg):
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Part 1: Sharp gap 1/8, uniform lattice stability (delta < 1/8), and p >= 2^962
# ---------------------------------------------------------------------------


def check(c, why):
    if not c:
        raise RuntimeError(why)


def invpow(k):
    return F(1, 1 << k)


def box(radii):
    return (prod(2*x + 1 for x in radii),
            6 * prod(2*x for x in radii))


def buffered(H, b, mu, P):
    check(H >= 2 and 0 < b < 1, "buffer domain")
    check(mu <= b/(4*H), "mandatory/forbidden budget")
    check(P >= 512*H*H/b, "integer correction threshold")
    J = 16*H
    E = mu + F(4*J, P)
    check(H*E < 1 and H*E + mu + F(J, P) <= b, "cover + shave")
    check(2*H + 5 < J, "word, floor and frame")


def four_gap():
    # For the sorted D formulas compare the deficit linear form
    # to every desired individual loss. Variables are nonnegative.
    # First case: 1-x, y, z, three midpoint slacks.
    de = (1, 1, 3, 1, 1, 1)
    for loss in [(1, 0, 0, 0, 0, 0),
                 (0, 2, 0, 1, 0, 0),
                 (0, 0, 2, 0, 1, 0),
                 (0, 0, 2, 0, 0, 1)]:
        check(all(a <= 2*b for a, b in zip(loss, de)), "one corner")
    # Second case: 1-x, 1-y, z, the two midpoint slacks.
    de = (1, 1, 3, 1, 1)
    for loss in [(1, 0, 0, 0, 0), (0, 1, 0, 0, 0),
                 (0, 0, 2, 1, 0), (0, 0, 2, 0, 1)]:
        check(all(a <= b for a, b in zip(loss, de)), "two corners")
    x, y, z = F(1), F(1, 8), F(0)
    weights = [x, y, z] + [max(0, 1-2*v) for v in (y, z, z)]
    check(4-sum(weights) == F(1, 8), "sharp example mass")
    check(sum(w > F(3, 4) for w in weights) == 3, "sharp example heavy")
    gap = F(1, 8)
    check(1-gap > F(2, 3), "hollow terminal hull")
    check(2*F(1, 3) == F(2, 3), "barycentric dilation")
    check(1-2*gap == F(3, 4) > F(1, 2), "clopen gain threshold")
    check(F(1, 4) + F(1, 6) < F(1, 2), "subdivision gain")
    # Nonpositive integral side coordinates with sum -1
    sites = [(a, b) for a, b in product(range(-1, 1), repeat=2)
             if a+b == -1]
    check(set(sites) == {(-1, 0), (0, -1)}, "corner cone")


def check_effective_2_962():
    four_gap()
    P = 1 << 962             # lower bound for p; do not need to find a prime
    la0, C0 = invpow(13), 1 << 14
    eta0, be0, a0 = invpow(16), invpow(75), invpow(42)
    G = 8/be0
    check(G == 1 << 78, "simultaneous radius")
    G = int(G)
    Ng, Hg = box([G]*3)
    check(P > max(2*G, Hg) and P >= 2/be0, "global residue bounds")
    check(P >= 2/la0 and C0*la0/2 >= 1, "global greedy steps")
    check(la0**3/6 >= a0 and la0 < 1, "move basis density")
    check(2*C0*be0/eta0 <= a0/4, "coset concentration")
    check(2*F(3, 4) > 1, "fiber sum coverage")

    loss0 = F(8, P) + 16*la0 + 27*eta0
    check(9-loss0 > 4, "bases available")
    Jg = 16*Hg
    dmin = 1-8*la0-F(Jg*Ng, P)
    loss1 = loss0 + F(2*Jg*Ng, P)
    mass1 = 9-loss1
    check(dmin > F(99, 100) and mass1 > F(89, 10), "shifted slice")
    check(mass1 - 2 > 4, "inner quantile levels")
    w = F(9, 5)
    check(min(2*dmin, dmin+mass1-8) >= w > 1, "width lower bound")
    # 1+2/sqrt(3)<3
    check(2**2 < (3-1)**2*3, "planar flatness upper bound")
    depth = F(1, 2) - 1/(2*w)
    check(depth >= F(2, 9) and 1/depth + F(3, 2) <= 6, "slope reset")
    check(3/dmin < 4 and 6/dmin < 8, "widths of normalized body")

    R, Rc = 1 << 15, 16
    N = (2*R + 1)**2
    H = 1 << 33
    b = invpow(44)
    check(2*(2*R)**2 <= H and 2*R+1 < P, "square minors/injection")
    check(N*b < invpow(11), "planar shave cost")
    tail = lambda rad: F(2*(4+8), rad-9)
    check(mass1-tail(Rc)-N*b > 4, "central frame exists")
    loss2 = loss1 + tail(R) + N*b
    check(9-loss2 > 8, "planar stability or extension")

    d0 = 2*(2*Rc)**2
    minor = 2*(2*Rc)*(R+Rc)
    L = 1 << 23
    check(d0 + 3*minor < L and d0+1 <= L, "relation lengths")
    la, C, ze, be = invpow(104), 1 << 105, invpow(25), invpow(252)
    mu = 3*L*la
    buffered(H, b, mu, P)
    check((b-mu)*P > L and 9-loss2-mu > 4, "nonzero move available")
    check(P >= 2/la and C*la/2 >= 1 and la <= F(1, 2), "kernel growth")
    check(P >= 2/be and 4*C*be/la <= invpow(16)*ze, "kernel Fourier")
    check(invpow(16) < F(1, 6), "frame swaps good")
    check((L+1)*ze < 1, "central relation realization")
    B3 = 2*L*(8/be)
    check(B3 == 1 << 279, "third coordinate radius")
    B3 = int(B3)
    Nf, Hf = box([R, R, B3])
    loss3 = loss2 + mu + 36*invpow(16) + 9*ze + invpow(11)

    for n, h, rad in [(Ng, Hg, G), (Nf, Hf, B3)]:
        check(P > max(h, 2*rad), "final injection and basis change")
        buffered(h, F(1, 2048*n), F(0), P)
    check((P >> 1) < 512*2048*Nf*Hf**2 <= P, "leading threshold")
    check(loss0+invpow(11) <= loss3 and loss2 <= loss3, "all stops")
    check(loss3 < F(1, 198) < F(1, 8), "uniform stability window")
    check(66*2*loss3 < 1 and P >= 11, "local absorption")
    print("common gap 1/8; lattice window delta < 1/8; p >= 2^962")


# ---------------------------------------------------------------------------
# Part 2: p = 7 occupancy budget, signed trace (s <= 92, eta <= 86), 48/55 prism
# ---------------------------------------------------------------------------

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def take(q, shift):
    return (1,) + tuple(q[i] | shift(q[i-1]) for i in range(1,7))

# Translation permutations, acting on bit sets on (Z/7)^d.
def translations(d):
    N = 7**d
    ret = []
    for v in range(N):
        ops = []
        for i in range(d):
            p = 7**i
            u = (v//p) % 7
            if u:
                lo = sum(1 << j for j in range(N) if j//p % 7 < 7-u)
                ops.append((p*u, p*(7-u), lo, ((1<<N)-1)^lo))
        def sh(a, ops=tuple(ops)):
            for k,l,lo,hi in ops:
                a = ((a & lo)<<k) | ((a & hi)>>l)
            return a
        ret.append(sh)
    return ret

def mul(d, x, k):
    return sum(((x//7**i*k) % 7)*7**i for i in range(d))

tr2 = translations(2)
tr3 = translations(3)
minus2 = [tr2[mul(2,i,-1)] for i in range(49)]
minus3 = [tr3[mul(3,i,-1)] for i in range(343)]
empty = (1,0,0,0,0,0,0)

def regular():
    # Reframe a coplanar quartet using any ordered triangle of it.
    def canonical(P):
        vals = []
        for a,b,c,d in permutations(P):
            u,v = (b%7-a%7, b//7-a//7)
            w,z = (c%7-a%7, c//7-a//7)
            det = (u*z-v*w)%7
            if det == 0:
                return -1
            x,y = (d%7-a%7, d//7-a//7)
            inv = pow(det,5,7)
            vals.append(((z*x-w*y)*inv)%7 + 7*(((-v*x+u*y)*inv)%7))
        return min(vals)

    multiples = [tuple(1<<mul(3,y,k) for k in range(1,7))
                 for y in range(343)]
    def ok(q,y):
        return not any(a & b for a,b in zip(multiples[y],q[6:0:-1]))
    def add(q,y):
        s = minus3[y]
        a = [1]
        for j in range(1,7):
            a.append(q[j] | s(a[-1]))
        return tuple(a)
    def more(q,left,need):
        cand = [y for y in left if ok(q,y)]
        if len(cand)<need:
            return False
        if need==1:
            return True
        for i in range(len(cand)-need+1):
            if more(add(q,cand[i]),cand[i+1:],need-1):
                return True
        return False
    for p in range(49):
        if p in (0,1,7) or canonical((0,1,7,p)) != p:
            continue
        q = empty
        for y in (0,1,7,p,49):
            if not ok(q,y):
                break
            q = add(q,y)
        else:
            guard(not more(q,list(range(50,343)),5), "ten large sites")

# Row catalog. Row identifiers are global, bit-list indices local to size.
rot = [[((a<<j)|(a>>(7-j))) & 127 for a in range(128)] for j in range(7)]
neg = [sum(1<<((-i)%7) for i in bits(a)) for a in range(128)]
plus = []
for a in range(128):
    s = [0]*128
    for b in range(1,128):
        bit = b & -b
        s[b] = s[b-bit] | rot[bit.bit_length()-1][a]
    plus.append(s)

row = []
sums = []
large = []
mx = []
level = [[] for _ in range(13)]
norm = [[] for _ in range(13)]
unit = [[] for _ in range(13)]
idof = {}

def tx(v,k,h):
    return tuple(sorted((k*x+h)%7 for x in v))

for a in range(13):
    for v in combinations_with_replacement(range(7),a):
        counts = [v.count(i) for i in range(7)]
        if max(counts)>6:
            continue
        s = [1]+[0]*7
        for i,x in enumerate(v):
            for j in range(min(i+1,7),0,-1):
                s[j] |= rot[x][s[j-1]]
        if s[7]&1:
            continue
        u = len(row)
        idof[v] = u
        row.append(v)
        sums.append(s)
        mx.append(max(counts))
        large.append(sum(c>=4 for c in counts))
        level[a].append(u)
        if not v or v==min(tx(v,1,-x) for x in set(v)):
            norm[a].append(u)
            if not v or v==min(tx(v,k,-k*x) for k in range(1,7)
                               for x in set(v)):
                unit[a].append(u)

# okbits[a][j][b]: rows with j-sums disjoint from height mask b
okbits = []
for L in level:
    byj = [None]
    for j in range(1,7):
        singles = [sum(1<<i for i,u in enumerate(L)
                       if not (sums[u][j]>>x)&1) for x in range(7)]
        t = [(1<<len(L))-1]*128
        for b in range(1,128):
            k = b & -b
            t[b] = t[b-k] & singles[k.bit_length()-1]
        byj.append(t)
    okbits.append(byj)

@lru_cache(None)
def limrows(a,h,g):
    return sum(1<<i for i,u in enumerate(level[a])
               if mx[u]<=h and large[u]<=g)

def plane(n,g):
    # A plane of target size n, at most g large sites.
    def capacity(holes,h,g):
        z = holes.bit_count()
        return z*min(3,h)+min(g,z)*max(0,h-3)
    def fill(q,js,need,b,h,g):
        if not need:
            return True
        caps = [(min(b,capacity(127 ^ ((q[6]>>(7*j))&127),h,g)),j)
                for j in js]
        total = sum(c for c,j in caps)
        if total<need:
            return False
        c,j = min(caps)
        rest = tuple(i for i in js if i!=j)
        for size in range(max(0,need-total+c),min(c,need)+1):
            mask = limrows(size,h,g)
            for k in range(1,min(6,size)+1):
                f = (q[7-k]>>(7*((k*j)%7))) & 127
                mask &= okbits[size][k][f]
                if not mask:
                    break
            if size==need and mask:
                return True
            for i in bits(mask):
                u = level[size][i]
                z = q
                for x in row[u]:
                    z = take(z,minus2[x+7*j])
                if fill(z,rest,need-size,b,h,g-large[u]):
                    return True
        return False

    for a in range(1,13):
        h = min(6,(8*a-n)//7)
        if h<1:
            continue
        for u in unit[a]:
            if mx[u]>h or large[u]>g:
                continue
            for b in range((n-a+5)//6,min(a,n-a)+1):
                for v in norm[b]:
                    r = g-large[u]-large[v]
                    if r<0 or mx[v]>h:
                        continue
                    su,sv = sums[u],sums[v]
                    cap = sum(min(b,capacity(127 ^ neg[plus[su[j-1]][sv[7-j]]],
                                             h,r)) for j in range(2,7))
                    if cap<n-a-b:
                        continue
                    q = tuple(sum(neg[plus[su[k-i]][sv[i]]] << (7*((-i)%7))
                                  for i in range(k+1)) for k in range(7))
                    if fill(q,tuple(range(2,7)),n-a-b,b,h,r):
                        return True
    return False

def signed():
    n = 92
    B = comb(n,7)
    E = 343*(3*n+18*9)-n*n
    guard(B<2**40 and E==141770,"profile constants")
    cost = [sum(t>=a for a in (20,21,23,24)) for t in range(25)]
    # Base-2^40 digits. Each Z-degree uses 14 digits to accommodate
    # the unwrapped product of two residue coefficients (X-degree <=12).
    w = 40
    M = ((1<<(7*w))-1)*sum(1<<(14*w*k) for k in range(8))
    def fold(a,b):
        z = a*b
        return (z & M) + ((z>>(7*w)) & M)
    one = [[sum(comb(t,k)<<(w*(14*k+(k*j)%7))
                for k in range(min(7,t)+1)) for t in range(25)] for j in range(7)]
    @lru_cache(None)
    def two(i,a,b):
        return fold(one[i][a],one[i+1][b])
    @lru_cache(None)
    def three(a,b,c):
        return fold(two(0,a,b),one[2][c])
    @lru_cache(16384)
    def four(d,e,f,g):
        return fold(two(3,d,e),two(5,f,g))
    c = [0,1]
    for p in range(2,8):
        c = [(p-1)*(c[i] if i<len(c) else 0)+(c[i-1] if i else 0)
             for i in range(p+1)]
    guard(c[1:]==[720,1764,1624,735,175,21,1],"cycles")
    digit = (1<<w)-1
    for t in combinations_with_replacement(range(25),7):
        if sum(t)!=n or sum(cost[k] for k in t)>9:
            continue
        D = 7*sum(k*k for k in t)-n*n
        R = isqrt((D-1)//2)+1
        if E*sum(c[j]*R**(j-2) for j in range(2,8)) < B*factorial(7):
            continue
        # Affine 2-transitivity: put two largest entries at 0,1.
        for z,d,e,f,g in set(permutations(t[:5])):
            v = (three(t[6],t[5],z)*four(d,e,f,g))>>(98*w)
            K = (v & digit) + ((v>>(7*w)) & digit)
            guard(E*(7*K-B)+B*D>0, "signed trace")

def prism():
    # Projected bases numbered as x+7y. Corners, then midpoints 01,02,12.
    base = (0,2,14,1,7,8)
    outside = ((1<<343)-1) ^ sum(127<<(7*b) for b in base)
    clipped = []
    for v in row:
        clipped.append(idof[tuple(x for x in range(7)
                                  for _ in range(min(3,v.count(x))))])
    @lru_cache(16384)
    def dp(tab):
        if not tab:
            return empty
        q = dp(tab[:-1])
        off = 7*base[len(tab)-1]
        for x in row[tab[-1]]:
            q = take(q,minus3[off+x])
        return q
    def extend(q,allowed,r):
        possible = allowed & ~q[6]
        if r==1:
            return bool(possible)
        if r==7 and possible.bit_count()<2:
            return False
        while possible:
            bit = possible & -possible
            y = bit.bit_length()-1
            if extend(take(q,minus3[y]),possible,r-1):
                return True
            possible -= bit
        return False
    @lru_cache(65536)
    def coretest(tab):
        return extend(dp(tab),outside,7)
    @lru_cache(131072)
    def side(u,v,m):
        s,t = sums[u],sums[v]
        return (okbits[m][5][neg[plus[s[1]][t[1]]]]
                & okbits[m][3][neg[plus[s[2]][t[2]]]]
                & okbits[m][1][neg[plus[s[3]][t[3]]]])
    @lru_cache(65536)
    def links(u,b,m):
        return tuple((v,mask) for v in norm[b] if (mask:=side(u,v,m)))
    # If a nontrivial corner is present, we can normalize the first
    # such corner modulo heights' units as well as translations.
    firstok = set(u for L in unit for u in L)
    nontriv = [len(set(v))>1 for v in row]
    scalar = [sum(1<<i for i,u in enumerate(L)
                  if row[u]==min(tx(row[u],k,0) for k in range(1,7)))
              for L in level]
    @lru_cache(8192)
    def ids(m,mask):
        return tuple(level[m][i] for i in bits(mask))
    for a,b,c in combinations_with_replacement(range(13),3):
        for d in range(min(12,24-a-b)+1):
            for e in range(min(12,24-a-c)+1):
                f = 48-a-b-c-d-e
                if not 0<=f<=min(12,24-b-c):
                    continue
                for u in unit[a]:
                    for v,A in links(u,b,d):
                        if not nontriv[u] and v not in firstok:
                            continue
                        for w,B in links(u,c,e):
                            h = nontriv[u] or nontriv[v]
                            if not h and w not in firstok:
                                continue
                            C = side(v,w,f)
                            if not C:
                                continue
                            I = A if h or nontriv[w] else A & scalar[d]
                            for x in ids(d,I):
                                for y in ids(e,B):
                                    for z in ids(f,C):
                                        t = (u,v,w,x,y,z)
                                        ct = tuple(clipped[i] for i in t)
                                        if coretest(ct):
                                            guard(not extend(dp(t),outside,7),
                                                  "48 inside, 7 outside")

def check_p7_budget_signed_and_48():
    regular()
    for n,g in ((20,0),(21,1),(23,2),(24,3)):
        guard(not plane(n,g),"planar occupancy")
    signed()
    prism()
    guard(2*4+5*10==58 and 2*2+5*3>3*6,"degree split")
    print("s <= 92; eta <= 86; triangular threshold <= 48")


# ---------------------------------------------------------------------------
# Part 3: p = 7 Chevalley-Warning count residues and r = 1..6 prism tables
# ---------------------------------------------------------------------------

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
        guard(len(seq) <= self.n, "verification check failed")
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
    guard(vals[0] == 1 and vals[p] == 0, "verification check failed")
    guard(all(v == ((1-i//p) % p if i%p == 0 else 0) for i,v in enumerate(vals)), "verification check failed")
    # Differences on every subcube, with forced occupied indices and
    # sufficient remaining free indices; multiplying by a monomial simply
    # fixes those indices as well.
    for size in range(2*p, n+1):
        for pinned in range(n-size+1):
            guard(sum((-1)**j*choose(size,j)*vals[pinned+j]
                       for j in range(size+1)) % p == 0, "verification check failed")
    totals = [choose(n,j*p)*vals[j*p] % p for j in range(n//p+1)]
    guard(all(sum(a*b for a,b in zip(row,totals)) % p == 0
               for row in warning_rows(n,p)), "verification check failed")
    return totals


def incidence():
    p = 7
    directions = [v for v in product(range(p),repeat=3)
                  if any(v) and next(t for t in v if t) == 1]
    guard(len(directions) == 57, "verification check failed")
    pts = list(product(range(p),repeat=3))
    planes = [{x for x in pts if sum(a*b for a,b in zip(v,x))%7 == c}
              for v in directions for c in range(p)]
    guard(len(planes) == 399 and all(len(h) == 49 for h in planes), "verification check failed")
    guard(all(sum(x in h for h in planes) == 57 for x in pts), "verification check failed")
    # By translation and GL(3,7) transitivity this is the common pair number.
    o = (0,0,0)
    guard(all(sum(o in h and x in h for h in planes) == 8 for x in pts if x!=o), "verification check failed")
    guard((7**3-7)//(7**2-7)*(3*7-7)+4 == 116, "verification check failed")
    return planes


def check_count_residues():
    p, n = 7, 55
    dp = CountTable(p,n)
    small = [(1,2,3),(2,3,1),(4,2,3),(6,5,1),(0,2,2),(0,0,0),(1,2,3)]
    brute = [sum(all(sum(x[t] for x in subset)%p == 0 for t in range(3))
                 for subset in combinations(small,j)) for j in range(len(small)+1)]
    guard(dp.zero_counts(small) == brute, "verification check failed")
    X = [(0,0,0),(2,0,0),(0,2,0)]
    for x,y in ((1,0),(0,1),(1,1)):
        X += [(x,y,1),(x,y,6)]
    lower = X * 6
    guard(dp.zero_counts(lower,7)[7] == 0, "verification check failed")
    guard(dp.zero_counts([x for x in lower if x!=(0,0,0)],7)[1:] == [0]*7, "verification check failed")
    plane_seq = list(product((0,1),(0,1),(1,)))*6
    guard(dp.zero_counts(plane_seq,7)[1:] == [0]*7, "verification check failed")
    guard(dp.zero_counts([(0,0,1),(1,0,1)]*6,7)[1:] == [0]*7, "verification check failed")
    planes = incidence()
    # Seven free orbits of the linear transvection (x,y,z)->(x+y,y,z).
    # Only a whole orbit can be an invariant nonempty subset of size <=7.
    bases = [(t,t*t%7) for t in range(1,7)] + [(1,2)]
    short_example = {(x,y,z) for y,z in bases for x in range(7)}
    guard(len(short_example) == 49, "verification check failed")
    guard({((x+y)%7,y,z) for x,y,z in short_example} == short_example, "verification check failed")
    guard(max(len(short_example & h) for h in planes if (0,0,0) in h) <= 18, "verification check failed")
    short_counts = dp.zero_counts(sorted(short_example),7)[1:]
    guard(all(v % 7 == 0 for v in short_counts) and short_counts[-1] >= 7, "verification check failed")
    rows = warning_rows(n,p)
    guard(len(rows) == 31 and rank_mod(rows,p) == 5, "verification check failed")
    guard(rank_mod([row[3:] for row in rows], p) == 5, "verification check failed")
    minor_rows = (25, 28, 35, 42, 49)
    guard(rank_mod([rows[m - 25][3:] for m in minor_rows], p) == 5, "verification check failed")
    for prime in (3,5,7,11,13):
        totals = degree_witness(prime)
        if prime == 7:
            guard(totals == [1,0,0,0,0,0,0,1], "verification check failed")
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
        guard(counts[1] == first[7] and counts[1] > 0, "verification check failed")
        guard(all(sum(a*b for a,b in zip(row,counts)) % p == 0 for row in rows), "verification check failed")
        ss = set(seq)
        guard(max(len(ss & h) for h in planes) <= 24, "verification check failed")
        a, b = key
        residues = [v % 7 for v in counts]
        formula = [1, a, b, 6*a + 5*b, 2*a + 3*b, 4*a + 3*b, 4*a + 5*b, 1 + 2*a + b]
        guard(residues == [v % 7 for v in formula], "verification check failed")
        seen[key] = (trial, counts[1], residues)
        if len(seen) == 49:
            break
    guard(set(seen) == set(product(range(p), repeat=2)), "verification check failed")
    # Persistent witness for the exact N_7 cited in the text. A point is
    # encoded as x + 7*y + 49*z, independent of sample ordering.
    witness_codes = (
        8, 28, 36, 39, 40, 42, 43, 47, 52, 53, 54, 55, 61, 63, 75, 97,
        103, 105, 107, 116, 121, 137, 138, 157, 158, 160, 165, 166, 173,
        186, 194, 209, 213, 231, 235, 240, 245, 252, 265, 266, 270, 281,
        283, 287, 288, 290, 295, 298, 299, 307, 310, 323, 327, 337, 341,
    )
    witness = [(u % p, (u // p) % p, u // p**2) for u in witness_codes]
    guard(len(set(witness)) == n, "verification check failed")
    witness_counts = dp.zero_counts(witness)[::p]
    guard(witness_counts[1] == 591115, "verification check failed")
    guard([v % p for v in witness_counts] == [1, 0, 0, 0, 0, 0, 0, 1], "verification check failed")
    guard(rank_mod([s[2] for s in seen.values()],p) == 3, "verification check failed")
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
    guard(not (sums[7] & 1), "verification check failed")
    levels = [0] * r

    def visit(current, available, remaining):
        candidates = available & ~current[6]
        if remaining == 1 and candidates:
            raise RuntimeError("a zero-free extension of length 55 exists")
        for i in bit_indices(candidates):
            levels[r - remaining] += 1
            extended = list(current)
            adjoin_index(extended, NEGATIVE_POINTS[i])
            guard(not (extended[7] & 1), "verification check failed")
            # Every later index was already eligible; allow this value again.
            visit(extended, candidates & ~((1 << i) - 1), remaining - 1)

    visit(sums, OUTSIDE_NEGATIVES, r)
    guard(all(count == 0 for count in levels[1:]), "verification check failed")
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
        guard(sums == FULL_GROUP, "verification check failed")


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
        guard(result == row, "verification check failed")
    print("1,122 profiles; 53,649 direct extension tests; zero complete extensions.")


def main():
    check_effective_2_962()
    check_p7_budget_signed_and_48()
    check_count_residues()
    check_prism()
    print("ALL EFFECTIVE (p >= 2^962) AND SEVEN-TERM CHECKS PASSED.")


if __name__ == "__main__":
    main()
