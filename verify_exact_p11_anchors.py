"""Exact anchor and plane bounds for eleven-term zero sums.

Run with python3 -I -B -W error, with or without -O.
The only build dependency is a C++17 toolchain supporting 128-bit integers.
"""
import ast
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, isqrt, prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def check(statement, label):
    if not statement:
        raise ValueError(label)


def audit():
    nodes = list(ast.walk(ast.parse(Path(__file__).read_text(encoding="utf8"))))
    std = {"ast", "collections", "fractions", "functools", "itertools",
           "math", "pathlib", "subprocess", "sys", "tempfile"}
    imported = {n.module for n in nodes if isinstance(n, ast.ImportFrom)}
    imported.update(a.name for n in nodes if isinstance(n, ast.Import) for a in n.names)
    counts = (sum(isinstance(n, ast.Assert) for n in nodes),
              sum(isinstance(n, ast.Constant) and isinstance(n.value, float) for n in nodes),
              sum(isinstance(n, ast.Constant) and isinstance(n.value, complex) for n in nodes),
              len(imported - std))
    check(counts == (0, 0, 0, 0), counts)
    check(not any(isinstance(n, ast.Div) for n in nodes), "use explicit rational arithmetic")
    print("AST", "/".join(map(str, counts)), "no true division", flush=True)


def lower():
    base = [(0, 0, 0), (2, 0, 0), (0, 2, 0)]
    base += [(x, y, z) for x, y in [(1, 0), (0, 1), (1, 1)] for z in [-1, 1]]
    sums = [{(0, 0, 0)}] + [set() for _ in range(11)]
    for x, y, z in base[1:]:
        for _ in range(10):
            for j in range(11, 0, -1):
                sums[j].update(((a+x) % 11, (b+y) % 11, (c+z) % 11)
                               for a, b, c in sums[j-1])
    check(all((0, 0, 0) not in row for row in sums[1:]), "short lower bound")
    print("Lower witnesses verified at lengths 80 and 90", flush=True)


# The 52 maximal light histograms from the planar classification.
# Only their upper-bound property is used. Counts are in weight order 4,3,2,1.
MAXIMA = ((0, 0, 0, 16), (0, 0, 2, 12), (0, 0, 3, 10), (0, 0, 4, 8), (0, 0, 5, 6), (0, 0, 6, 4),
 (0, 0, 7, 2), (0, 0, 8, 0), (0, 1, 0, 12), (0, 1, 2, 9), (0, 1, 3, 7), (0, 1, 4, 5),
 (0, 2, 0, 10), (0, 2, 1, 8), (0, 2, 2, 6), (0, 2, 4, 3), (0, 2, 5, 1), (0, 3, 0, 7),
 (0, 3, 2, 4), (0, 3, 3, 2), (0, 4, 0, 5), (0, 4, 1, 3), (0, 4, 3, 0), (0, 5, 1, 1),
 (0, 6, 0, 0), (1, 0, 0, 11), (1, 0, 2, 8), (1, 0, 3, 6), (1, 1, 0, 9), (1, 1, 1, 7),
 (1, 1, 3, 4), (1, 1, 4, 2), (1, 1, 5, 0), (1, 2, 1, 5), (1, 2, 2, 3), (1, 3, 2, 1),
 (1, 4, 0, 2), (1, 4, 1, 0), (2, 0, 0, 8), (2, 0, 3, 3), (2, 1, 0, 6), (2, 1, 3, 1),
 (2, 2, 0, 4), (2, 2, 1, 2), (2, 2, 2, 0), (2, 3, 0, 1), (3, 0, 0, 5), (3, 0, 2, 2),
 (3, 0, 3, 0), (3, 1, 1, 1), (4, 0, 0, 2), (5, 0, 0, 0))


def profiles(m):
    for f, t, b in product(range(6), range(7), range(9)):
        h = m - b - t - f
        if not f <= t <= b <= h <= 16:
            continue
        if any(f <= a and t <= a+c and b <= a+c+d and h <= a+c+d+s
               for a, c, d, s in MAXIMA):
            yield h, b, t, f


def line_check():
    # Affine normalization sends two supported values to 0 and 1.
    peaks = [0]*4
    for k in range(2, 12):
        for more in combinations(range(2, 11), k-2):
            S = (0, 1) + more
            if any((2*a-b) % 11 in S for a in S for b in S if a != b):
                continue
            check(k <= 4, "line support")
            for w in product(range(1, 5), repeat=k):
                rows = [{0}] + [set() for _ in range(11)]
                for x, a in zip(S, w):
                    for _ in range(a):
                        for j in range(11, 0, -1):
                            rows[j].update((y+x) % 11 for y in rows[j-1])
                if 0 in rows[11] or any((a+1)*x % 11 in rows[a+1] for x, a in zip(S, w)):
                    continue
                for j in range(4):
                    peaks[j] = max(peaks[j], sum(min(j+1, x) for x in w))
    check(peaks == [4, 6, 8, 9], peaks)


def downsets():
    # Evaluate the extremal monomial down-set size for every degree used.
    for d in range(2, 11, 2):
        best = [0]*(d+1)
        required = [sum(1 << i for i in range(max(0, d-y), min(x, d)+1))
                    for x in range(11) for y in range(11)]
        for mask in range((1 << (d+1))-1):
            k = bin(mask).count("1")
            best[k] = max(best[k], sum((r & mask) == r for r in required))
        check(best == [d*(d+1)//2+(11-d)*k+k*(k-1)//2 for k in range(d+1)], best)


# Cost in selections, degree, dimension minus one, packet size.
PACKETS = ((1, 1, 0, 2), (1, 1, 1, 3), (1, 2, 0, 4), (1, 2, 1, 5),
           (1, 3, 0, 7), (2, 4, 2, 7))
SUBSETS = [(u, 0) for u in range(7)] + [(3, 3), (4, 4), (5, 4)]


def deficit(size, u, line):
    rank = min(size, u)
    if size in (3, 5):
        rank = min(rank, (2 if size == 3 else 3)+u-line)
    return size-rank


def packings():
    for r in range(1, 6):
        for packets in combinations_with_replacement(PACKETS, r):
            k, d, c, size = map(sum, zip(*packets))
            if k > 5 or size > 18 or d < 2*k-1:
                continue
            deficits = [sum(deficit(s, u, line) for _, _, _, s in packets)
                        for u, line in SUBSETS]
            yield k, d, c, deficits


def scores(m, profile, systems, table):
    h, b, t, f = profile
    piles = [4]*f + [3]*(t-f) + [2]*(b-t) + [1]*(h-b)
    outside = []
    for u, line in SUBSETS:
        if u > h:
            outside.append(100)
            continue
        inside = sum(piles[:u])
        if line:
            inside = min(inside, min(9, 6+t+f, 8+f) + sum(piles[:u-line]))
        outside.append(m-inside)
    row = [0] + [-1]*5 + [0] + [-1]*5
    for k, d, c, deficits in systems:
        if all(x >= y for x, y in zip(outside, deficits)):
            if d >= 2*k:
                row[k] = max(row[k], min(c, 2*k))
            row[k+6] = max(row[k+6], min(c, 2*k-1))
    clip = m-t-f
    if clip >= 10:
        row[2] = max(row[2], 2)
    if clip >= 11:
        row[3] = max(row[3], 3)
    if clip >= 13:
        for k, c in enumerate((3, 4, 4), 2):
            row[k] = max(row[k], c)
    if clip >= 14:
        row[4] = max(row[4], 5)
    if clip >= 15:
        row[5] = max(row[5], 5)
    if clip >= 16:
        row[4] = max(row[4], 6)
        row[5] = max(row[5], 6)
    for k, dim in enumerate(table.get((m, t+f), ()), 1):
        row[k] = max(row[k], dim-1)
    for k in range(1, 6):
        row[k+6] = max(row[k+6], min(2*k-1, row[k]))
    return row


def options(table):
    systems = list(packings())
    base = {}
    for m in range(6, 19):
        for profile in profiles(m):
            base[m, profile] = scores(m, profile, systems, table)
    for m in range(7, 19):
        groups = {}
        for profile in profiles(m):
            h, b, t, f = profile
            row = base[m, profile].copy()
            padded = [0] + [-1]*5
            # Fix a single pad occurrence first. All k choices then use
            # the remaining plane. Also try (k+1)-sums directly.
            for j in range(4):
                if profile[j] == (profile[j+1] if j<3 else 0):
                    continue
                smaller = list(profile)
                smaller[j] -= 1
                other = base[m-1, tuple(smaller)]
                for k in range(1, 6):
                    padded[k] = max(padded[k], other[k])
            for k in range(1, 5):
                padded[k] = max(padded[k], min(2*k, row[k+7]))
            groups.setdefault(t+f, []).append(row+padded)
        prev = [99]*18
        for charge in sorted(groups):
            row = list(map(min, zip(prev, *groups[charge])))
            if row != prev:
                yield (m, charge, *row)
            prev = row


def coefficients():
    c = [1000000, 841254, 415415, -142315, -654861, -959493]
    s = [0]
    unit = c[0]

    def value(a):
        x = Fraction(2*a, unit)
        return x**5+x**4-4*x**3-3*x*x+3*x+1

    check(100*(unit-c[1]+1) < 9*(unit+c[1]-1), "angular wedge")
    for a in c[1:]:
        check(value(a-1)*value(a+1) < 0, "root enclosure")
        b = isqrt(unit**2-a*a)
        for edge in (a-1, a+1):
            check((b-6)**2 <= unit**2-edge**2 <= (b+6)**2, "sine enclosure")
        s.append(b)
    for j in (0, 1, 10, 2, 9, 3, 8, 4, 7, 5, 6):
        i = min(j, 11-j)
        yield j, c[i], s[i] if j < 6 else -s[i]


def partitions(n, lower_bound=1):
    if n == 0:
        yield ()
    for j in range(lower_bound, n+1):
        for tail in partitions(n-j, j):
            yield (j,) + tail


def spectral(n, moment, cutoff):
    K = 1331*moment-n*n+1
    # Remove a pair by Cauchy-Schwarz, then bound each remaining factor.
    low = 35 if n < 76 else 40
    cost = 0
    for part in partitions(11):
        if len(part) < 2:
            continue
        size = factorial(11)//prod(j**m*factorial(m) for j, m in Counter(part).items())
        cost += size*low**(len(part)-2)
    check(K*cost <= factorial(11)*comb(n, 11), "low-radius bound")

    def upper(r):
        q = Fraction(10*n*n+(n-11)*r*r, (n-1)*n*n)**11
        scale = 10**20
        return Fraction(isqrt(q.numerator*scale*scale//q.denominator)+1, scale)

    a, b = upper(0), upper(cutoff)
    chord = Fraction(10*a, 2*low**2) + Fraction(b-a, cutoff**2)
    check(K*chord <= 1, "intermediate radius")
    return K


NATIVE = r'''

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using ll = long long;
using U = __uint128_t;
const U all = ((U)1 << 121) - 1;
U bits[121], masks[11], fmap[11][16][256];
int mul[11][121], add[121][121], subt[121][121];
inline int pop(U u) {
  return __builtin_popcountll(u) + __builtin_popcountll(u >> 64);
}
inline int low(U u) {
  return (uint64_t)u ? __builtin_ctzll(u) : 64 + __builtin_ctzll(u >> 64);
}
inline U dil(U a, int d) {
  if (d == 1)
    return a;
  U out = 0;
  for (int i = 0; i < 16 && a; i++) {
    out |= fmap[d][i][(unsigned char)a];
    a >>= 8;
  }
  return out;
}
inline U sh(U a, int t) {
  int k = t % 11;
  U aa = a & masks[k];
  a = ((a ^ aa) << k) | (aa >> (11 - k));
  k = t - k;
  return ((a << k) & all) | (a >> (121 - k));
}
int inv[11], powers[121][66];
void init() {
  for (int i = 0; i < 121; i++) {
    bits[i] = (U)1 << i;
    for (int j = 0; j <= 10; j++) {
      if (i % 11 + j >= 11)
        masks[j] |= bits[i];
      mul[j][i] = (i % 11 * j) % 11 + 11 * ((i / 11 * j) % 11);
      if (i * j % 11 == 1)
        inv[j] = i % 11;
    }
    for (int j = 0; j < 121; j++) {
      add[i][j] = (i % 11 + j % 11) % 11 + 11 * ((i / 11 + j / 11) % 11);
      subt[i][j] =
          (i % 11 - j % 11 + 11) % 11 + 11 * ((i / 11 - j / 11 + 11) % 11);
    }
    int p = 0;
    for (int d = 0; d <= 10; d++)
      for (int a = 0; a <= d; a++) {
        int x = 1;
        for (int b = 0; b < d; b++)
          x = x * (b < a ? i % 11 : i / 11) % 11;
        powers[i][p++] = x;
      }
  }
  for (int k = 1; k <= 10; k++)
    for (int i = 0; i < 121; i++)
      for (int j = 0; j < 256; j++)
        if (j & (1 << (i % 8)))
          fmap[k][i / 8][j] |= bits[mul[k][i]];
}
struct Rows {
  U r[11];
  Rows() {
    r[0] = 1;
    for (int i = 1; i <= 10; i++)
      r[i] = 0;
  }
  void augment(int j, int m) {
    for (int t = 1; m; t *= 2) {
      int k = min(m, t);
      m -= k;
      for (int i = 10; i >= k; i--)
        r[i] |= sh(r[i - k], mul[k][j]);
    }
  }
};
// Elimination of rows ordered by degree. Return once c+1 top pivots occur.
int H(int k, U E, int c) {
  int d = 2 * k, top = (d + 1) * (d + 2) / 2, pre = top - d - 1;
  int r[66][68], x[68];
  int used[66] = {};
  int ret = 0;
  while (E) {
    int a = low(E);
    E ^= bits[a];
    for (int i = 0; i < top; i++)
      x[i] = powers[a][i];
    for (int i = 0; i < top; i++) {
      int e = x[i] % 11;
      if (!e)
        continue;
      if (!used[i]) {
        used[i] = 1;
        if (i >= pre && ++ret > c)
          return ret;
        for (int j = i + 1; j < top; j++)
          r[i][j] = x[j] % 11 * (11 - inv[e]) % 11;
        break;
      }
      for (int j = i + 1; j < top; j++)
        x[j] += r[i][j] * e;
    }
  }
  return ret;
}

U block[121][121];
int mn4[121];
int sites[20] = {0, 1, 11};
long long n6, n7, bad6, weak6;
void error(const char *s, int n) {
  fprintf(stderr, "error %s: ", s);
  for (int i = 0; i < n; i++)
    fprintf(stderr, "%d ", sites[i]);
  fprintf(stderr, "\n");
  exit(1);
}
bool enough(U E, int k, int c) {
  int d = 2 * k;
  if (pop(E) > d * (d + 1) / 2 + (11 - d) * c + c * (c - 1) / 2)
    return true;
  return H(k, E, c) > c;
}
U after(U free, int n, int x) {
  for (int i = 0; i < n; i++)
    free &= ~block[sites[i]][x];
  return free & ~bits[x];
}
bool legal(int n) {
  Rows R;
  for (int i = 0; i < n; i++) {
    int x = sites[i];
    if (R.r[10] & bits[mul[10][x]])
      return false;
    R.augment(x, 1);
  }
  for (int i = 0; i < n; i++) {
    int x = sites[i], a = count(sites, sites + n, x);
    if (R.r[a + 1] & bits[mul[a + 1][x]])
      return false;
  }
  return true;
}
void third(Rows R, U free, int n) {

  if (n >= 8 && enough(R.r[3], 3, 3))
    return;
  if (n == 11) {
    if (legal(n))
      error("third", n);
    return;
  }
  while (free) {
    int x = low(free);
    free ^= bits[x];
    Rows S = R;
    S.augment(x, 1);
    sites[n] = x;
    third(S, after(free, n, x), n + 1);
  }
}
// Split fourteen slots into two distinct seven-sets. For each possible
// intersection, an outside element must preserve badness after every swap.
long long weakPairs, branches, completed;
void pairEnd(Rows R, U free, int n) {
  if (n == 14) {
    completed++;
    if (!enough(R.r[4], 4, 5) && legal(14))
      error("two sevens", 14);
    return;
  }
  while (pop(free) >= 14 - n) {
    int x = low(free);
    free ^= bits[x];
    sites[n] = x;
    Rows S = R;
    S.augment(x, 1);
    pairEnd(S, after(free, n, x), n + 1);
  }
}
void pairs(Rows S, U free) {
  weakPairs++;
  U weak[7] = {};
  for (int j = 0; j < 7; j++) {
    U a = 0, b = 0;
    for (int i = 0; i < 7; i++)
      if (i != j) {
        b |= sh(a, sites[i]);
        a |= bits[sites[i]];
      }
    for (U q = free; q;) {
      int x = low(q);
      q ^= bits[x];
      if (!enough(b | sh(a, x), 2, 3))
        weak[j] |= bits[x];
    }
  }
  for (int d = 0; d < 128; d++) {
    U pool = free;
    int n = 7;
    for (int j = 0; j < 7; j++)
      if (d >> j & 1)
        sites[n++] = sites[j];
      else
        pool &= weak[j];
    if (pop(pool) < 14 - n)
      continue;
    branches++;
    Rows R = S;
    for (int i = 7; i < n; i++)
      R.augment(sites[i], 1);
    pairEnd(R, pool, n);
  }
}
bool parallel(U E) {
  for (int u = 0; u < 12; u++) {
    int m = 0;
    for (U q = E; q;) {
      int x = low(q);
      q ^= bits[x];
      int j = u == 11 ? x % 11 : (x / 11 + u * x) % 11;
      m |= 1 << j;
    }
    if (__builtin_popcount(m) <= 2)
      return true;
  }
  return false;
}
long long eight, exceptional;
void test6(Rows R, U free) {
  n6++;
  int h = H(2, R.r[2], 3);
  weak6 += h <= 3;
  if (h < 3) {
    bad6++;
    third(R, free | R.r[1], 6);
  }
  // All seventh and eighth distinct sites after a minimizing frame.
  U ext = free;
  for (int i = 0; i < 121; i++)
    if (mn4[i] < sites[3] || i <= sites[5])
      ext &= ~bits[i];
  for (U q = ext; q;) {
    int x = low(q);
    q ^= bits[x];
    sites[6] = x;
    n7++;
    Rows S = R;
    S.augment(x, 1);
    int v = h >= 4 ? 4 : H(2, S.r[2], 3);
    if (v < 3)
      error("seven", 7);
    if (v < 4)
      pairs(S, after(free, 6, x));
    for (U t = after(q, 6, x); t;) {
      int y = low(t);
      t ^= bits[y];
      sites[7] = y;
      eight++;
      if ((v < 4 && !enough(S.r[2] | sh(S.r[1], y), 2, 3)) ||
          !enough(S.r[3] | sh(S.r[2], y), 3, 3)) {
        exceptional++;
        if (!parallel(S.r[1] | bits[y]))
          error("eight", 8);
      }
    }
  }
}
int min4(int y) {
  int a[4] = {0, 1, 11, y}, best = 121;
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++)
      if (j != i)
        for (int k = 0; k < 4; k++)
          if (k != j && k != i) {
            int u = subt[a[j]][a[i]], v = subt[a[k]][a[i]],
                p = subt[a[6 - i - j - k]][a[i]];
            int det = (u % 11 * (v / 11) - v % 11 * (u / 11) + 110) % 11;
            if (!det)
              continue;
            int x =
                (p % 11 * (v / 11) - v % 11 * (p / 11) + 110) * inv[det] % 11;
            int z =
                (u % 11 * (p / 11) - p % 11 * (u / 11) + 110) * inv[det] % 11;
            best = min(best, x + 11 * z);
          }
  return best;
}
void ranks() {
  init();
  for (int i = 0; i < 121; i++)
    for (int j = 0; j < 121; j++)
      block[i][j] = bits[subt[mul[2][i]][j]] | bits[subt[mul[2][j]][i]] |
                    bits[mul[6][add[i][j]]];
  U start = all;
  Rows R;
  for (int i = 0; i < 3; i++) {
    start = after(start, i, sites[i]);
    R.augment(sites[i], 1);
  }
  for (int a = 0; a < 121; a++)
    if (start & bits[a])
      mn4[a] = min4(a);
  for (int a = 0; a < 121; a++)
    if ((start & bits[a]) && mn4[a] == a) {
      U free = after(start, 3, a);
      for (int i = 0; i < 121; i++)
        if (mn4[i] < a)
          free &= ~bits[i];
      sites[3] = a;
      Rows S = R;
      S.augment(a, 1);
      for (U b = free; b;) {
        int x = low(b);
        b ^= bits[x];
        sites[4] = x;
        Rows T = S;
        T.augment(x, 1);
        for (U c = after(b, 4, x); c;) {
          int y = low(c);
          c ^= bits[y];
          sites[5] = y;
          Rows V = T;
          V.augment(y, 1);
          test6(V, after(after(after(start, 3, a), 4, x), 5, y));
        }
      }
    }
  printf("%lld %lld %lld %lld %lld %lld %lld %lld %lld\n", n6, weak6, bad6, n7,
         weakPairs, branches, completed, eight, exceptional);
}
int support[20], wt[20], need[20];
long long shapes[21][12];
int info[21][12][6];
// Extend a prefix of nonincreasing weights using exact sum and center tests.
void expand(int i, Rows r, U pool) {
  if (!need[i]) {
    int m = 0, e = 0;
    for (int j = 0; j < i; j++) {
      m += wt[j];
      e += max(0, wt[j] - 2);
    }
    shapes[m][e]++;
    if (m == 19 &&
        (pop(r.r[7]) < 116 || pop(r.r[8]) < 120 || pop(r.r[9]) < 120))
      exit(1);
    for (int k = 1; k <= 5; k++) {
      int &a = info[m][e][k];
      if (shapes[m][e] == 1)
        a = 2 * k + 1;
      if (a > 0 && !enough(r.r[k], k, a - 1))
        a = H(k, r.r[k], 2 * k + 1);
    }
    return;
  }
  U mask = pool;
  int w = need[i];
  for (int j = 1; j <= w; j++) {
    U ban = r.r[11 - j];
    for (int l = 0; l < i; l++)
      if (j <= wt[l] + 1)
        ban |= sh(r.r[wt[l] + 1 - j], mul[10 - wt[l]][support[l]]);
    mask &= ~dil(ban, 11 - inv[j]) & ~dil(r.r[j + 1], inv[j + 1]);
    if (!mask)
      return;
  }
  if (i >= 2 && wt[i - 1] == w)
    mask &= ~(((U)1 << (support[i - 1] + 1)) - 1);
  int remaining = 1;
  while (need[i + remaining] == w)
    remaining++;
  if (pop(mask) < remaining)
    return;
  if (i >= 2 && !(r.r[1] >> 11))
    mask &= 4095;
  while (mask) {
    int x = low(mask);
    mask ^= bits[x];
    support[i] = x;
    wt[i] = w;
    Rows s = r;
    s.augment(x, w);
    expand(i + 1, s, pool ^ bits[x]);
  }
}
void planar() {
  int count;
  if (scanf("%d", &count) != 1)
    exit(1);
  for (int j = 0; j < count; j++) {
    int n = 0;
    for (int w = 4; w >= 1; w--) {
      int a;
      if (scanf("%d", &a) != 1)
        exit(1);
      while (a--)
        need[n++] = w;
    }
    need[n] = 0;
    support[0] = 0;
    support[1] = 1;
    wt[0] = need[0];
    wt[1] = need[1];
    Rows r;
    r.augment(0, wt[0]);
    r.augment(1, wt[1]);
    expand(2, r, all ^ 3);
  }
  for (int m = 10; m <= 20; m++)
    for (int e = 0; e < 11; e++)
      if (shapes[m][e]) {
        printf("%d %d %lld", m, e, shapes[m][e]);
        for (int k = 1; k <= 5; k++)
          printf(" %d", info[m][e][k]);
        printf("\n");
      }
}
// Process the exceptional words in increasing order of their price cutoff.
// Entries k and k+6 represent a k-selection in degrees 2k and 2k-1.
// Entry k+12 represents a (k+1)-selection in degree 2k.
namespace geom {
using Sig = array<int, 18>;
struct Choice {
  int e, t, f, b;
  Sig value;
};
vector<Choice> opt[19];
int height[11], mass[11];
bool pad[11];
using Pattern = array<int, 11>;
vector<Pattern> pat[12];
Pattern p;
void build(int i, int rest, int u, int top, int odd) {
  if (!rest) {
    if (odd < 0 && pad[u % 11]) {
      Pattern plan = p;
      // If the padding height was already used, replace its whole
      // choice by k+1 at degree 2k, with disjointness already certified.
      for (int j = 0; j < i; j++)
        if (p[j] && (height[j] + u) % 11 == 0) {
          plan[j] = 12 + p[j];
          auto &first = opt[mass[j]][0].value;
          top += first[plan[j]] - first[p[j]];
        }
      if (top >= 10)
        pat[i].push_back(plan);
    } else if (odd == 0 && u % 11 == 0 && top >= 10)
      pat[i].push_back(p);
    return;
  }
  if (i >= 11 || mass[i] < 7)
    return;
  for (int x = min(5, rest); x >= 0; x--)
    for (int y = 0; y <= int(x && odd > 0); y++) {
      int slot = x + 6 * y;
      auto v = opt[mass[i]][0].value[slot];
      if (v < 0 && (odd >= 0 || opt[mass[i]][0].value[12 + x] < 0))
        continue;
      p[i] = slot;
      build(i + 1, rest - x, u + height[i] * x, top + v, odd - y);
    }
}
int prices[21][12][10][29];
Sig w[11];
int maxB, maxF, maxT, maxE;
long long stops;
void visit(int i, int e, int t, int f, int b, int cutoff) {
  b = max(b, t);
  if (e > maxE || t > maxT || f > maxF || b > maxB ||
      prices[e][t][f][b] <= cutoff)
    return;
  for (const auto &v : pat[i]) {
    int sum = 0, j = 0;
    for (; j < i; j++) {
      int a = w[j][v[j]];
      if (a < 0)
        break;
      sum += a;
    }
    if (j == i && sum >= 10)
      return;
  }
  if (i == 11 || mass[i] < 7) {
    stops++;
    for (int a = e; a <= maxE; a++)
      for (int d = t; d <= maxT; d++)
        for (int g = f; g <= maxF; g++)
          for (int r = b; r <= maxB; r++)
            prices[a][d][g][r] = min(prices[a][d][g][r], cutoff);
    return;
  }
  for (const auto &a : opt[mass[i]]) {
    w[i] = a.value;
    visit(i + 1, e + a.e, t + a.t, f + a.f, b + a.b, cutoff);
  }
}
void analyze(vector<array<int, 12>> &words, const int *z, int moment, int u) {
  int count;
  if (scanf("%d", &count) != 1)
    exit(1);
  for (int j = 0; j < count; j++) {
    Choice row;
    int m;
    if (scanf("%d%d%d%d%d", &m, &row.e, &row.t, &row.f, &row.b) != 5)
      exit(1);
    for (int &x : row.value)
      if (scanf("%d", &x) != 1)
        exit(1);
    opt[m].push_back(row);
  }
  for (int m = 7; m <= 18; m++)
    if (opt[m].empty())
      exit(1);
  maxB = u;
  if (scanf("%d%d%d", &maxF, &maxT, &maxE) != 3)
    exit(1);
  for (auto &a : prices)
    for (auto &d : a)
      for (auto &g : d)
        for (int &r : g)
          r = moment;
  sort(words.begin(), words.end());
  for (const auto &word : words) {
    array<int, 11> order;
    for (int i = 0; i < 11; i++) {
      order[i] = i;
      pad[(11 - z[i]) % 11] = word[1 + i] > 0;
    }
    sort(order.begin(), order.end(), [&](int i, int j) {
      return word[i + 1] == word[j + 1] ? i < j : word[i + 1] > word[j + 1];
    });
    for (int i = 0; i < 11; i++) {
      mass[i] = word[1 + order[i]];
      height[i] = z[order[i]];
    }
    for (auto &v : pat)
      v.clear();
    build(0, 10, 0, 0, -1);
    build(0, 11, 0, 0, 2);
    visit(0, 0, 0, 0, 0, word[0]);
  }
  printf("%lld\n", stops);
  for (int t = 0; t <= 11; t++)
    for (int f = 0; f <= min(9, t); f++) {
      for (int b = t; b <= maxB; b++)
        printf("%d ", (t > maxT || f > maxF || t + f > maxE)
                          ? 0
                          : prices[t + f][t][f][b]);
      printf("\n");
    }
}
} // namespace geom
namespace trace {
int n, b, e, T, M;
ll B, K, lowsq;
vector<array<int, 12>> words;
int c[11], s[11], z[11];
int q[11];
ll ct = 0;
ll suf[12][100][5][5];
using rows = array<array<ll, 11>, 12>;
unordered_map<ll, rows> cache;
rows top;
ll tp = 0;
void update(rows &R, int j, int a) {
  int step = z[j];
  for (int i = 0; i < a; ++i)
    for (int k = 11; k; k--) {
      for (int h = step; h < 11; h++)
        R[k][h] += R[k - 1][h - step];
      for (int h = 0; h < step; h++)
        R[k][h] += R[k - 1][11 + h - step];
    }
}
// Exact cyclic convolution of two disjoint blocks of indexed occurrences.
inline void price(int sq) {
  ll u = 1, v = 1;
  for (int i = 0; i < 5; i++)
    u = u * 40 + q[i];
  for (int i = 5; i < 11; i++)
    v = v * 40 + q[i];
  if (u != tp) {
    tp = u;
    top = {};
    top[0][0] = 1;
    for (int i = 0; i < 5; i++)
      update(top, i, q[i]);
  }
  auto it = cache.try_emplace(v);
  rows &r = it.first->second;
  if (it.second) {
    r[0][0] = 1;
    for (int i = 5; i < 11; i++)
      update(r, i, q[i]);
  }
  ll h = 0;
  for (int k = 0; k <= 11; k++) {
    h += top[k][0] * r[11 - k][0];
    for (int i = 1; i < 11; i++)
      h += top[k][i] * r[11 - k][11 - i];
  }
  ll H = h * 11 - B, D = 11 * sq - n * n;
  if (H < 0 && (__int128)K * (-H) > (__int128)B * D) {
    array<int, 12> word;
    word[0] = (int)(((__int128)B * D / (-H) + n * n - 1) / 1331);
    copy(q, q + 11, word.begin() + 1);
    words.push_back(word);
  }
}
// Bound all completions using projection order and three sector inequalities.
void go(int i, int rem, int ex, ll x, ll y, int sq) {
  auto a = suf[i][rem][ex];
  if ((x + a[0]) * (x + a[0]) + (y + a[1]) * (y + a[1]) <= lowsq)
    return;
  if (y + a[2] < -6 * n || 3 * x - 10 * y + a[3] < -63 * n ||
      20 * x + 3 * y + a[4] < 20LL * T * 1000000 - 38 * n)
    return;
  if (i == 11) {
    ct++;
    if (M)
      price(sq);
    return;
  }
  for (int r = max(0, rem - (10 - i) * b - ex); r <= min(rem, b + ex); r++) {
    int next = ex - max(0, r - b);
    if (i == 10 && r != rem)
      continue;
    q[i] = r;
    go(i + 1, rem - r, next, x + r * c[i], y + r * s[i], sq + r * r);
  }
}
void solve() {
  int maxB;
  if (scanf("%d%d%d%d", &n, &T, &M, &maxB) != 4)
    exit(1);
  for (int i = 0; i < 11; i++)
    if (scanf("%d%d%d", z + i, c + i, s + i) != 3)
      exit(1);
  b = 18;
  e = 0;
  B = 1;
  for (int i = 1; i <= 11; i++)
    B = B * (n + 1 - i) / i;
  K = 1331 * M - n * n + 1;
  lowsq = (T * 1000000LL - 8 * n) * (T * 1000000LL - 8 * n);
  for (int i = 0; i < 11; i++)
    for (int rem = 0; rem <= n; rem++)
      for (int ex = 0; ex <= e; ex++) {
        auto a = suf[i][rem][ex];
        for (int m = 0; m < 5; m++) {
          int v[11];
          for (int j = i; j < 11; j++)
            v[j] = m == 0   ? c[j]
                   : m <= 2 ? s[j]
                   : m == 3 ? 3 * c[j] - 10 * s[j]
                            : 20 * c[j] + 3 * s[j];
          if (m >= 2)
            sort(v + i, v + 11, greater<int>());
          int r = rem;
          for (int j = i; j < 11; j++) {
            int take = min(r, b + (j == i ? ex : 0));
            a[m] += take * v[j];
            r -= take;
          }
        }
      }
  go(0, n, e, 0, 0, 0);
  printf("%lld %zu\n", ct, words.size());
  geom::analyze(words, z, M, maxB);
}
} // namespace trace
namespace spatial {
struct Mask {
  U a[11] = {};
  int size() const {
    int n = 0;
    for (U x : a)
      n += pop(x);
    return n;
  }
  int take() {
    for (int i = 0; i < 11; i++)
      if (a[i]) {
        int j = low(a[i]);
        a[i] ^= bits[j];
        return 121 * i + j;
      }
    return -1;
  }
  void remove(int x) { a[x / 121] &= ~bits[x % 121]; }
  void intersect(const Mask &b) {
    for (int i = 0; i < 11; i++)
      a[i] &= b.a[i];
  }
  void unite(const Mask &b) {
    for (int i = 0; i < 11; i++)
      a[i] |= b.a[i];
  }
  void subtract(const Mask &b) {
    for (int i = 0; i < 11; i++)
      a[i] &= ~b.a[i];
  }
  Mask shift(int x) const {
    Mask r;
    int z = x / 121;
    for (int i = 0; i < 11; i++)
      r.a[(z + i) % 11] = sh(a[i], x % 121);
    return r;
  }
  Mask dilate(int w) const {
    Mask r;
    for (int i = 0; i < 11; i++)
      r.a[i * w % 11] = dil(a[i], w);
    return r;
  }
};
int scaled[11][1331];
int site[12] = {0, 1, 11, 121}, anchor, goal = 8;
int lightSupport, markedFours, lastWeight = 2;
// In the additional three-anchor searches we mark either five triples,
// four fours, or three fours and one triple. We then try the least
// remaining sites at weight one, always restoring the full initial pool.
bool extended() { return anchor == 3 && goal == 9; }
int endMarks() { return markedFours == 3 ? 8 : 7; }
int weight(int i) {
  if (i < anchor)
    return 10;
  if (anchor == 4 && goal == 9)
    return i < 7 ? 3 : i == 7 ? 2 : lastWeight;
  if (extended() && i >= endMarks())
    return 1;
  return i < markedFours ? 4 : 3;
}
struct Sums {
  Mask r[11];
  Sums() { r[0].a[0] = 1; }
  void append(int i) {
    int m = weight(i);
    for (int step = 1; m; step *= 2) {
      int t = min(step, m);
      m -= t;
      for (int j = 10; j >= t; j--)
        r[j].unite(r[j - t].shift(scaled[11 - t][site[i]]));
    }
  }
  Mask choices(int n, Mask q, int upto) const {
    for (int i = 0; i < n; i++)
      q.remove(site[i]);
    for (int j = 1; j <= upto; j++) {
      Mask bad = r[11 - j];
      for (int i = anchor; i < n; i++) {
        int d = weight(i) + 1;
        if (j <= d)
          bad.unite(r[d - j].shift(scaled[d][site[i]]));
      }
      q.subtract(bad.dilate(inv[j]));
      q.subtract(r[j + 1].dilate(11 - inv[j + 1]));
    }
    return q;
  }
  bool colors(int n, Mask q, int need) const {
    if (q.size() < need)
      return false;
    Mask bad = r[9];
    for (int i = anchor; i < n; i++) {
      int w = weight(i);
      bad.unite(r[w - 1].shift(scaled[w + 1][site[i]]));
    }
    int groups = 0;
    while (q.size()) {
      if (++groups >= need)
        return true;
      Mask part = q;
      for (int x; (x = part.take()) >= 0;) {
        q.remove(x);
        part.intersect(bad.shift(scaled[10][x]));
      }
    }
    return false;
  }
};
Mask full;
long long nodes[12], pass[12];
void search(const Sums &r, int n, Mask q) {
  nodes[n]++;
  if (n >= 7) {
    int need = lightSupport + anchor - n;
    Mask singles = r.choices(n, extended() && n > endMarks() ? q : full, 1);
    if (!r.colors(n, singles, need))
      return;
    pass[n]++;
    if (n == goal)
      return;
    if (extended() && n >= endMarks()) {
      q = singles;
      while (q.size() >= need) {
        site[n] = q.take();
        Sums t = r;
        t.append(n);
        search(t, n + 1, q);
      }
      return;
    }
  }
  q = r.choices(n, q, weight(n));
  while (q.size() >= (extended() ? endMarks() : goal) - n) {
    site[n] = q.take();
    Sums t = r;
    t.append(n);
    search(t, n + 1, q);
  }
}
// A separate search at length 97. First select three triples.
// A fourth distinct marked light site has weight at least two.
void mixed(const Sums &r, int n, Mask q) {
  nodes[n]++;
  if (n < 7) {
    q = r.choices(n, q, 3);
    while (q.size() >= 7 - n) {
      site[n] = q.take();
      Sums t = r;
      t.append(n);
      mixed(t, n + 1, q);
    }
    return;
  }
  Mask singles = r.choices(n, full, 1);
  if (!r.colors(n, singles, 43 + 4 - n))
    return;
  pass[n]++;
  if (n == 9)
    return;
  if (n == 8 && r.colors(n, singles, 46)) {
    // Exactly four double-or-heavier lights. Take the first of 46 singletons.
    lastWeight = 1;
    Mask pool = singles;
    while (pool.size() >= 46) {
      site[8] = pool.take();
      Sums t = r;
      t.append(8);
      nodes[10]++;
      if (t.colors(9, t.choices(9, pool, 1), 45))
        pass[10]++;
    }
    lastWeight = 2;
  }
  // At least two further doubles beyond the three triples.
  q = r.choices(n, n == 7 ? singles : q, 2);
  for (int x; (x = q.take()) >= 0;) {
    site[n] = x;
    Sums t = r;
    t.append(n);
    mixed(t, n + 1, q);
  }
}
using Rel = array<int, 5>;
Rel relation(int x) {
  int a = x % 11, b = x / 11 % 11, c = x / 121;
  return {(a + b + c + 10) % 11, (11 - a) % 11, (11 - b) % 11, (11 - c) % 11,
          1};
}
int key(Rel r) {
  int best = 1000000;
  for (int j = 1; j <= 10; j++) {
    int v[5];
    for (int i = 0; i < 5; i++)
      v[i] = r[i] * j % 11;
    sort(v, v + anchor);
    sort(v + anchor, v + 5);
    int k = 0;
    for (int x : v)
      k = 11 * k + x;
    best = min(best, k);
  }
  return best;
}
void check3(int ell, int fours, int fourth, int target) {
  site[3] = fourth;
  markedFours = fours;
  goal = target;
  lightSupport = ell == 2 ? 34 : ell == 3 ? (fours == 5 ? 35 : 31) : 34;
  anchor = ell;
  if (extended())
    lightSupport = markedFours == 6 ? 37 : 36;
  for (int x = 0; x < 1331; x++)
    for (int k = 0; k < 11; k++)
      scaled[k][x] = mul[k][x % 121] + 121 * ((x / 121 * k) % 11);
  for (auto &a : full.a)
    a = all;
  Sums base;
  for (int i = 0; i < 4; i++)
    base.append(i);
  if (ell == 4) {
    auto pool = base.choices(4, full, 3);
    int count = 0;
    for (int x; (x = pool.take()) >= 0;) {
      count++;
      site[4] = x;
      Sums t = base;
      t.append(4);
      if (target == 8)
        search(t, 5, pool);
      else
        mixed(t, 5, pool);
      if (fourth != 121) {
        if (x != 121)
          exit(1);
        break;
      }
      // Permute the four barycentric coordinates of the tetrahedron.
      int a = x % 11, b = x / 11 % 11, c = x / 121;
      int u[] = {(34 - a - b - c) % 11, a, b, c};
      sort(u, u + 4);
      do {
        pool.remove(u[1] + 11 * u[2] + 121 * u[3]);
      } while (next_permutation(u, u + 4));
    }
    printf("%d %d %d", fourth, target, count);
    for (int i = 6; i <= (target == 8 ? 8 : 10); i++)
      printf(" %lld %lld", nodes[i], pass[i]);
    printf("\n");
    if (!count || pass[target] || pass[10])
      exit(1);
    return;
  }
  auto pool = base.choices(4, full, weight(4));
  using Score = pair<int, int>;
  map<int, Score> order;
  for (int x; (x = pool.take()) >= 0;) {
    int id = key(relation(x));
    if (order.count(id))
      continue;
    site[4] = x;
    Sums t = base;
    t.append(4);
    order[id] = {t.choices(5, full, weight(5)).size(), x};
  }
  // Normalize a five-set of smallest order among spanning five-subsets.
  for (auto a : order) {
    int x = a.second.second;
    site[4] = x;
    Sums t = base;
    t.append(4);
    if (fours == 5) {
      search(t, 5, full);
      continue;
    }
    auto q = t.choices(5, full, weight(5));
    auto u = relation(x);
    for (int y; (y = q.take()) >= 0;) {
      auto v = relation(y);
      v[4] = 0;
      bool keep = true;
      for (int j = ell; j < 5; j++)
        if (u[j] || v[j]) {
          Rel r;
          int h = 0;
          for (int i = 0; i < 5; i++)
            if (i != j)
              r[h++] = (u[j] * v[i] - v[j] * u[i] + 110) % 11;
          r[h] = u[j];
          if (order.at(key(r)) < a.second) {
            keep = false;
            break;
          }
        }
      if (keep) {
        site[5] = y;
        Sums s = t;
        s.append(5);
        if (extended() && markedFours != 6) {
          // The further heavy sites have the seed weight. Their indices
          // increase after y, and every pair must respect the seed order.
          Mask candidates, available = q;
          auto allowed = [&](Rel r) {
            auto it = order.find(key(r));
            return it != order.end() && it->second >= a.second;
          };
          for (int z; (z = available.take()) >= 0;) {
            Rel w = relation(z);
            auto pairAllowed = [&](Rel l) {
              Rel r;
              for (int i = 0; i < 3; i++)
                r[i] = (l[3] * w[i] - w[3] * l[i] + 110) % 11;
              r[3] = (11 - w[3]) % 11;
              r[4] = l[3];
              return allowed(r);
            };
            if (allowed(w) && pairAllowed(u) && pairAllowed(v))
              candidates.a[z / 121] |= bits[z % 121];
          }
          search(s, 6, candidates);
        } else
          search(s, 6, full);
      }
    }
  }
  if (order.empty() || pass[goal])
    exit(1);
  printf("%d %zu", ell, order.size());
  for (int i = 6; i <= goal; i++)
    printf(" %lld %lld", nodes[i], pass[i]);
  printf("\n");
}
} // namespace spatial

int main() {
  int task;
  if (scanf("%d", &task) != 1)
    return 1;
  if (task == 3) {
    init();
    int ell, four, site, target;
    if (scanf("%d%d%d%d", &ell, &four, &site, &target) != 4)
      return 1;
    spatial::check3(ell, four, site, target);
    return 0;
  }
  if (task == 1) {
    ranks();
    planar();
  } else if (task == 2)
    trace::solve();
  else
    return 1;
}
'''


def outside_bound():
    # Classes for 0, 1-2, 3-4, 5-8, 9-12, 13-16 and 17-20.
    tests = [[] for _ in range(11)]
    for k in (2, 3, 4):
        for p in combinations_with_replacement(range(1, 11), k):
            if sum(p) % 11 == 0:
                tests[max(p)].append((0 if k < 4 else 4, tuple(Counter(p).items())))
    charges = [0]*11

    def visit(i, total):
        if i == 11:
            return total
        best = 0
        for x in (0, 2, 4, 8, 12, 16, 20):
            charges[i] = x
            if x and any(all(charges[j] and (r == 1 or charges[j] >= 4) for j, r in p)
                         and sum((charges[j]-1)//4 for j, _ in p) > limit
                         for limit, p in tests[i]):
                break
            best = max(best, visit(i+1, total+x))
        return best

    check(visit(1, 0) == 46, "outside 19-term plane")


def build(temp):
    root = Path(temp)
    file = root.joinpath("verify.cpp")
    exe = root.joinpath("verify")
    file.write_text(NATIVE, encoding="utf8")
    # MacPorts alternative for a machine with no working xcrun driver.
    llvm = Path("/opt/local/libexec/llvm-14/bin")
    sdk = Path("/Library/Developer/CommandLineTools/SDKs/MacOSX12.1.sdk")
    if sys.platform == "darwin" and all(p.exists() for p in
                                        [llvm.joinpath("clang++"), llvm.joinpath("ld64.lld"), sdk]):
        obj = root.joinpath("verify.o")
        subprocess.run([llvm.joinpath("clang++"), "-O3", "-std=c++17", "-arch", "arm64",
                        "-isysroot", sdk, "-c", file, "-o", obj], check=True)
        subprocess.run([llvm.joinpath("ld64.lld"), "-arch", "arm64", "-platform_version",
                        "macos", "12.1", "12.1", "-syslibroot", sdk, "-o", exe, obj,
                        "-lc++", "-lSystem"], check=True)
    else:
        subprocess.run(["c++", "-O3", "-std=c++17", file, "-o", exe], check=True)
    return exe


def run(exe, rows):
    data = "".join(" ".join(map(str, row))+"\n" for row in rows)
    output = subprocess.run([exe], input=data, text=True, stdout=subprocess.PIPE,
                            check=True).stdout
    return [tuple(map(int, line.split())) for line in output.splitlines()]


def planar(exe):
    required = []
    for m in range(15, 20):
        for h, b, t, f in profiles(m):
            if m >= 17 or (m == 16 and t+f >= 1) or (m == 15 and t+f >= 3):
                required.append((f, t-f, b-t, h-b))
    # Exactly seven distinct sites at clipped mass thirteen.
    result = run(exe, [(1,), (1+len(required),), (0, 0, 6, 1), *required])
    check(result[0] == (14974, 1133, 214, 297624, 416, 5453, 17249, 3913082, 40), result[0])
    print("Six to eight sites", *result[0], flush=True)
    table = {}
    counts = Counter()
    for m, e, count, *dims in result[1:]:
        check(len(dims) == 5 and (m, e) not in table, "thick slice data")
        table[m, e] = dims
        counts[m] += count
    check(table.pop((13, 0)) == [2, 5, 7, 8, 8], "seven sites at mass 13")
    check(set(table) == {(4*f+3*c+2*d+s, 2*f+c) for f, c, d, s in required},
          "missing planar calculations")
    check([counts[i] for i in range(15, 20)] == [1029264, 190702, 8474, 529, 12], counts)
    print("Rooted planar counts at masses 15 to 19", *(counts[j] for j in range(15, 20)),
          flush=True)
    return table


def entries(table):
    rules = list(options(table))
    for i, (m, e, *row) in enumerate(rules):
        end = rules[i+1][1] if i+1 < len(rules) and rules[i+1][0] == m else 100
        members = [(t, f, b) for h, b, t, f in profiles(m) if e <= t+f < end]
        check(members, "empty charge interval")
        yield (m, e, *map(min, zip(*members)), *row)


def sweep(exe, rules, counts, n, M, T, U, F, C, E):
    K = spectral(n, M, T)
    data = run(exe, [(2,), (n, T, M, U), *coefficients(), (len(rules),), *rules, (F, C, E)])
    leaves, bad = data[0]
    print("n, moment, K, cutoff, leaves, negative, updates",
          n, M, K, T, leaves, bad, data[1][0], flush=True)
    check((leaves, bad, data[1][0]) == counts, "trace enumeration")
    caps = {}
    groups = [(f, t) for t in range(12) for f in range(min(9, t)+1)]
    check(len(data) == len(groups)+2, "incomplete sweep")
    for (f, t), values in zip(groups, data[2:]):
        check(len(values) == U-t+1, "missing price thresholds")
        for u, cap in enumerate(values, t):
            check(0 <= cap <= M, "invalid threshold")
            check(not cap or (f <= F and t <= C and t+f <= E), "outside sweep")
            caps[f, t, u] = cap
    return caps


def targets(L):
    F, T, U = [(8, 10, 27), (7, 9, 21), (6, 7, 17), (0, 6, 11)][L-1]
    for f in range(F+1):
        for t in range(f, T+1):
            for u in range(t, U+1):
                if f+t+2*u <= 91-10*L:
                    yield f+L, t+L, u+L


def survives(ell, n, caps):
    for f, t, u in targets(ell):
        if ell in (2, 3) and f >= 6 and t >= 8:
            continue
        if ell == 3 and (t >= 8 or (t == 7 and f >= 6)):
            continue
        if ell == 4 and (t >= 8 or (n >= 73 and t == 7 and u >= 8)):
            continue
        if n+6*f+4*t+2*u > caps[f, t, u]:
            yield (f-ell, t-f, u-t, n-f-t-2*u)


# The full residual descriptions are compared by set equality, not just by size.
def boundary():
    lower_d = {(1, 2): 14, (1, 3): 1, (2, 0): 14,
               (2, 1): 1, (2, 2): 0, (3, 0): 0}
    return {(a, c, d, 61-4*a-3*c-2*d) for (a, c), lo in lower_d.items()
            for d in range(lo, 18-a-c)}


def spatial_checks(exe):
    plans = [(2, 6, 121, 8), (3, 6, 121, 8), (3, 5, 121, 8)]
    plans.extend((4, 4, point, goal) for goal in (8, 9) for point in (12, 13, 14, 121))
    further = {3: (3, 110, 16059, 0, 378204, 129941, 2003160, 4066, 397105, 0),
               7: (3, 103, 11203, 0, 188687, 68, 12676, 3, 448, 0),
               6: (3, 103, 11203, 0, 886419, 2005, 419105, 58, 9939, 0)}
    plans.extend((3, f, 121, 9) for f in further)
    for ell, f, point, goal in plans:
        record = run(exe, [(3, ell, f, point, goal)])
        check(len(record) == 1 and record[0][-1] == 0, record)
        row = record[0]
        if ell == 3 and goal == 9:
            check(row == further[f], row)
        elif ell == 4:
            check(row[:3] == (point, goal, 55 if point == 121 else 1), row)
            check(row[-3] == 0 if goal == 9 else row[-2] > 0, "four-anchor test")
        else:
            check(row[:2] == (ell, 106 if ell == 2 else 103) and row[-2] > 0, row)
        print("Spatial", ell, f, *row, flush=True)


def main():
    audit()
    lower()
    line_check()
    downsets()
    outside_bound()
    check([len(list(targets(i))) for i in range(1, 5)] == [1353, 840, 469, 63],
          "input layer counts")
    left = boundary()
    check(len(left) == 59, "residual table")
    with TemporaryDirectory() as tmp:
        exe = build(tmp)
        spatial_checks(exe)
        rules = list(entries(planar(exe)))
        check(len(rules) == 62, "local score rows")
        for args, counts in [
                ((85, 239, 49, 28, 9, 11, 20), (9408126, 38396, 0)),
                ((79, 199, 45, 23, 7, 11, 16), (32159400, 216439, 0)),
                ((73, 170, 41, 20, 7, 10, 15), (70641868, 723238, 26))]:
            caps = sweep(exe, rules, counts, *args)
            n = args[0]
            for ell in {85: [1], 79: [2, 3, 4], 73: [3, 4]}[n]:
                actual = set(survives(ell, n, caps))
                expected = left if (n, ell) == (73, 3) else set()
                check(actual == expected, (n, ell, sorted(actual ^ expected)))
                print("Original length, anchors, unresolved", n+6*ell, ell, len(actual), flush=True)
    remaining4 = {(0, c, d, 51-3*c-2*d) for c in range(4) for d in range(12-c)}
    check(len(remaining4) == 42, "four-anchor residual boundary")
    print("At 91 the L=1,2,3 exclusions are 999 + 840 + 410 = 2249 of 2308")
    print("Residual lists at 91: 59 histograms for L=3 and 42 per core for L=4.")
    print("PASS  anchor bounds and residual histograms at length 91")


if __name__ == "__main__":
    main()
