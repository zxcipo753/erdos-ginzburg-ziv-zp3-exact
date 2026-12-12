"""Exact exclusion of the three- and four-anchor cases in C_11^3.
Requires Python 3.9+ and a C++17 compiler with 128-bit integers.
The Python wrapper runs the embedded serial checker in a temporary directory.
No external data files, third-party Python packages or network access are needed.
"""
import ast
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial, isqrt, prod
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

os.environ["OMP_NUM_THREADS"] = "1"


def check(statement, label):
    if not statement:
        raise ValueError(label)


def audit():
    nodes = list(ast.walk(ast.parse(Path(__file__).read_text(encoding="utf8"))))
    std = {
        "ast",
        "collections",
        "fractions",
        "itertools",
        "math",
        "os",
        "pathlib",
        "subprocess",
        "sys",
        "tempfile",
    }
    imported = {n.module for n in nodes if isinstance(n, ast.ImportFrom)}
    imported.update(a.name for n in nodes if isinstance(n, ast.Import) for a in n.names)
    counts = (
        sum(isinstance(n, ast.Assert) for n in nodes),
        sum(isinstance(n, ast.Constant) and isinstance(n.value, float) for n in nodes),
        sum(
            isinstance(n, ast.Constant) and isinstance(n.value, complex) for n in nodes
        ),
        len(imported - std),
    )
    check(counts == (0, 0, 0, 0), counts)
    check(
        not any(isinstance(n, ast.Div) for n in nodes),
        "use explicit rational arithmetic",
    )
    print(
        "AST",
        "/".join(map(str, counts)),
        "no true division, OMP_NUM_THREADS=1",
        flush=True,
    )


def lower():
    base = [(0, 0, 0), (2, 0, 0), (0, 2, 0)]
    base += [(x, y, z) for x, y in [(1, 0), (0, 1), (1, 1)] for z in [-1, 1]]
    sums = [{(0, 0, 0)}] + [set() for _ in range(11)]
    for x, y, z in base[1:]:
        for _ in range(10):
            for j in range(11, 0, -1):
                sums[j].update(
                    ((a + x) % 11, (b + y) % 11, (c + z) % 11)
                    for a, b, c in sums[j - 1]
                )
    check(all((0, 0, 0) not in row for row in sums[1:]), "short lower bound")
    print("Lower witnesses verified at lengths 80 and 90", flush=True)


# The 52 maximal light histograms from the planar classification.
# Only their upper-bound property is used. Counts are in weight order 4,3,2,1.
MAXIMA = (
    (0, 0, 0, 16),
    (0, 0, 2, 12),
    (0, 0, 3, 10),
    (0, 0, 4, 8),
    (0, 0, 5, 6),
    (0, 0, 6, 4),
    (0, 0, 7, 2),
    (0, 0, 8, 0),
    (0, 1, 0, 12),
    (0, 1, 2, 9),
    (0, 1, 3, 7),
    (0, 1, 4, 5),
    (0, 2, 0, 10),
    (0, 2, 1, 8),
    (0, 2, 2, 6),
    (0, 2, 4, 3),
    (0, 2, 5, 1),
    (0, 3, 0, 7),
    (0, 3, 2, 4),
    (0, 3, 3, 2),
    (0, 4, 0, 5),
    (0, 4, 1, 3),
    (0, 4, 3, 0),
    (0, 5, 1, 1),
    (0, 6, 0, 0),
    (1, 0, 0, 11),
    (1, 0, 2, 8),
    (1, 0, 3, 6),
    (1, 1, 0, 9),
    (1, 1, 1, 7),
    (1, 1, 3, 4),
    (1, 1, 4, 2),
    (1, 1, 5, 0),
    (1, 2, 1, 5),
    (1, 2, 2, 3),
    (1, 3, 2, 1),
    (1, 4, 0, 2),
    (1, 4, 1, 0),
    (2, 0, 0, 8),
    (2, 0, 3, 3),
    (2, 1, 0, 6),
    (2, 1, 3, 1),
    (2, 2, 0, 4),
    (2, 2, 1, 2),
    (2, 2, 2, 0),
    (2, 3, 0, 1),
    (3, 0, 0, 5),
    (3, 0, 2, 2),
    (3, 0, 3, 0),
    (3, 1, 1, 1),
    (4, 0, 0, 2),
    (5, 0, 0, 0),
)


def profiles(m):
    for f, t, b in product(range(6), range(7), range(9)):
        h = m - b - t - f
        if not f <= t <= b <= h <= 16:
            continue
        if any(
            f <= a and t <= a + c and b <= a + c + d and h <= a + c + d + s
            for a, c, d, s in MAXIMA
        ):
            yield h, b, t, f


def downsets():
    # Evaluate the extremal monomial down-set size for every degree used.
    for d in range(1, 11):
        best = [0] * (d + 1)
        required = [
            sum(1 << i for i in range(max(0, d - y), min(x, d) + 1))
            for x in range(11)
            for y in range(11)
        ]
        for mask in range((1 << (d + 1)) - 1):
            k = bin(mask).count("1")
            best[k] = max(best[k], sum((r & mask) == r for r in required))
        check(
            best
            == [
                d * (d + 1) // 2 + (11 - d) * k + k * (k - 1) // 2 for k in range(d + 1)
            ],
            best,
        )


def coefficients():
    c = [1000000, 841254, 415415, -142315, -654861, -959493]
    s = [0]
    unit = c[0]

    def value(a):
        x = Fraction(2 * a, unit)
        return x**5 + x**4 - 4 * x**3 - 3 * x * x + 3 * x + 1

    check(100 * (unit - c[1] + 1) < 9 * (unit + c[1] - 1), "angular wedge")
    for a in c[1:]:
        check(value(a - 1) * value(a + 1) < 0, "root enclosure")
        b = isqrt(unit**2 - a * a)
        for edge in (a - 1, a + 1):
            check(
                (b - 6) ** 2 <= unit**2 - edge**2 <= (b + 6) ** 2, "sine enclosure"
            )
        s.append(b)
    for j in (0, 1, 10, 2, 9, 3, 8, 4, 7, 5, 6):
        i = min(j, 11 - j)
        yield j, c[i], s[i] if j < 6 else -s[i]


def partitions(n, lower_bound=1):
    if n == 0:
        yield ()
    for j in range(lower_bound, n + 1):
        for tail in partitions(n - j, j):
            yield (j,) + tail


def spectral(n, moment, cutoff):
    K = 1331 * moment - n * n + 1
    # Remove a pair by Cauchy-Schwarz, then bound each remaining factor.
    low = 30
    cost = 0
    for part in partitions(11):
        if len(part) < 2:
            continue
        size = factorial(11) // prod(
            j**m * factorial(m) for j, m in Counter(part).items()
        )
        cost += size * low ** (len(part) - 2)
    check(K * cost <= factorial(11) * comb(n, 11), "low-radius bound")

    def upper(r):
        q = Fraction(10 * n * n + (n - 11) * r * r, (n - 1) * n * n) ** 11
        scale = 10**20
        return Fraction(isqrt(q.numerator * scale * scale // q.denominator) + 1, scale)

    a, b = upper(0), upper(cutoff)
    chord = Fraction(10 * a, 2 * low**2) + Fraction(b - a, cutoff**2)
    check(K * chord <= 1, "intermediate radius")
    return K


# The planar table and spatial search use different coordinate masks.
NATIVE = r"""


#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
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
  int d = k, top = (d + 1) * (d + 2) / 2, pre = top - d - 1;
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

// Supports with a second layer of repeated sites.
namespace binary {
const int bound[7] = {0, 0, 27, 47, 65, 74, 65};
const int cap[5] = {0, 0, 5, 7, 8};
struct Values {
  int v[7] = {}, r[5] = {};
  bool final() const {
    for (int k = 2; k <= 6; k++)
      if (v[k] < bound[k])
        return false;
    for (int k = 2; k <= 4; k++)
      if (r[k] < cap[k])
        return false;
    return true;
  }
};
Values minima[13][10];
long long counts[13][10];
int pt[16];
U ap[121][121];
// Among the points outside the frame 0,1,11 the increasing list must
// be lexicographically least over all ordered affine frames.
bool canonical(int n, U supp) {
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      if (j != i)
        for (int k = 0; k < n; k++)
          if (k != i && k != j) {
            int u = subt[pt[j]][pt[i]], v = subt[pt[k]][pt[i]];
            int det = (u % 11 * (v / 11) - v % 11 * (u / 11) + 110) % 11;
            if (!det)
              continue;
            int r = inv[det];
            U img = bits[0] | bits[1] | bits[11];
            for (int a = 0; a < n; a++)
              if (a != i && a != j && a != k) {
                int p = subt[pt[a]][pt[i]];
                int x =
                    ((p % 11 * (v / 11) - v % 11 * (p / 11) + 110) * r) % 11;
                int y =
                    ((u % 11 * (p / 11) - p % 11 * (u / 11) + 110) * r) % 11;
                img |= bits[x + 11 * y];
              }
            U delta = supp ^ img;
            if (delta && (img & bits[low(delta)]))
              return false;
          }
  return true;
}
Values record(int h, int d, const Rows &s, Values w) {
  counts[h][d]++;
  auto &m = minima[h][d];
  for (int k = 2; k <= 6; k++) {
    w.v[k] = min(bound[k], pop(s.r[k]));
    m.v[k] = min(m.v[k], w.v[k]);
  }
  for (int k = 2; k <= 4; k++) {
    if (w.r[k] < cap[k]) {
      int x = 2 * k, c = cap[k] - 1;
      w.r[k] = w.v[k] > x * (x + 1) / 2 + (11 - x) * c + c * (c - 1) / 2
                   ? cap[k]
                   : H(x, s.r[k], c);
    }
    m.r[k] = min(m.r[k], w.r[k]);
  }
  return w;
}
void doubles(int h, int d, const Rows &s, Values w, int from, U centers) {
  if (w.final() || h + d >= 16)
    return;
  for (int i = from; i < h; i++) {
    int x = pt[i];
    if ((s.r[10] & bits[mul[10][x]]) || (s.r[3] & bits[mul[3][x]]))
      continue;
    Rows next = s;
    next.augment(x, 1);
    U z = centers | bits[mul[3][x]];
    if (next.r[3] & z)
      continue;
    Values y = record(h, d + 1, next, w);
    doubles(h, d + 1, next, y, i + 1, z);
  }
}
void supports(int h, const Rows &s, Values w, U pool) {
  if (h >= 4 && h <= 8 && !canonical(h, s.r[1]))
    return;
  if (h >= 7) {
    w = record(h, 0, s, w);
    doubles(h, 0, s, w, 0, 0);
    if (h == 12 || w.final())
      return;
  }
  while (pool) {
    int x = low(pool);
    pool ^= bits[x];
    if (s.r[10] & bits[mul[10][x]])
      continue;
    U free = pool;
    for (int j = 0; j < h; j++)
      free &= ~ap[pt[j]][x];
    pt[h] = x;
    Rows next = s;
    next.augment(x, 1);
    supports(h + 1, next, w, free);
  }
}
void run() {
  for (int i = 0; i < 121; i++)
    for (int j = 0; j < 121; j++)
      ap[i][j] = bits[subt[mul[2][i]][j]] | bits[subt[mul[2][j]][i]] |
                 bits[mul[6][add[i][j]]];
  for (auto &a : minima)
    for (auto &x : a) {
      for (int k = 2; k <= 6; k++)
        x.v[k] = bound[k];
      for (int k = 2; k <= 4; k++)
        x.r[k] = cap[k];
    }
  pt[0] = 0;
  pt[1] = 1;
  pt[2] = 11;
  Rows S;
  U pool = all;
  for (int i = 0; i < 3; i++) {
    S.augment(pt[i], 1);
    pool &= ~bits[pt[i]];
    for (int j = 0; j < i; j++)
      pool &= ~ap[pt[i]][pt[j]];
  }
  supports(3, S, Values{}, pool);
  for (int h = 7; h <= 12; h++)
    for (int d = 0; d <= min(h, 16 - h); d++) {
      printf("%d %d %lld", h, d, counts[h][d]);
      for (int k = 2; k <= 6; k++)
        printf(" %d", minima[h][d].v[k]);
      for (int k = 2; k <= 4; k++)
        printf(" %d", minima[h][d].r[k]);
      puts("");
    }
}
} // namespace binary

namespace weights {
int support[20], wt[20], need[20];
int measure;
// Extend a prefix of nonincreasing weights using exact sum and center tests.
long long ct;
int sizes[11];
int info2[6][11];
void expand(int i, Rows r, U pool) {
  if (!need[i]) {

    ct++;
    for (int k = 1; k <= 10; k++)
      sizes[k] = min(sizes[k], pop(r.r[k]));
    if (!measure)
      return;
    for (int k = 1; k <= 5; k++)
      for (int d = max(1, 2 * k - 2); d <= min(10, 2 * k + 1); d++) {
        int &a = info2[k][d];
        if (!a)
          continue;
        int c = a - 1;
        if (pop(r.r[k]) <= d * (d + 1) / 2 + (11 - d) * c + c * (c - 1) / 2)
          a = min(a, H(d, r.r[k], c));
      }
    return;
  }
  U mask = pool;
  int w = need[i];
  for (int j = 1; j <= w; j++) {
    U ban = r.r[11 - j];
    for (int l = 0; l < i; l++)
      if (wt[l] != 10)
        if (j <= wt[l] + 1)
          ban |= sh(r.r[wt[l] + 1 - j], mul[10 - wt[l]][support[l]]);
    mask &=
        ~dil(ban, 11 - inv[j]) & (j < 10 ? ~dil(r.r[j + 1], inv[j + 1]) : all);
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

void run() {
  int a, f, c, d, u;
  while (scanf("%d%d%d%d%d%d", &a, &f, &c, &d, &u, &measure) == 6) {
    int n = 0;
    for (int i = 0; i < a; i++)
      need[n++] = 10;
    for (int w = 4; w; w--) {
      int a = w == 4 ? f : w == 3 ? c : w == 2 ? d : u;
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
    ct = 0;
    for (int i = 1; i <= 10; i++)
      sizes[i] = 121;
    for (int k = 1; k <= 5; k++)
      for (int j = 0; j <= 10; j++)
        info2[k][j] = measure ? j + 1 : 0;
    expand(2, r, all ^ 3);
    printf("%d %d %d %d %d %lld", a, f, c, d, u, ct);
    for (int i = 1; i <= 10; i++)
      printf(" %d", sizes[i]);
    for (int k = 1; k <= 5; k++)
      for (int j = max(1, 2 * k - 2); j <= min(10, 2 * k + 1); j++)
        printf(" %d", info2[k][j]);
    puts("");
    fflush(stdout);
  }
}
} // namespace weights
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

int site[10] = {0, 1, 11, 121};
const int anchor = 4, trip = 2, goal = 10;
int weight(int i) { return i < 4 ? 10 : i < 6 ? 3 : 2; }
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

ll nodes[11], passes[11];

void extend(const Sums &r, int n, Mask pool) {
  nodes[n]++;
  if (n >= 7) {
    int need = 41 - n;
    Mask single = r.choices(n, full, 1);
    if (!r.colors(n, single, need))
      return;
    passes[n]++;
    if (n == goal)
      return;
  }
  if (weight(n) != weight(n - 1))
    pool = full;
  Mask q = r.choices(n, pool, weight(n));
  int more = weight(n) == 3 ? 4 + trip - n : 10 - n;
  if (q.size() < more)
    return;
  while (q.size() >= more) {
    site[n] = q.take();
    Sums t = r;
    t.append(n);
    extend(t, n + 1, q);
  }
}
void spatial(int z) {
  site[3] = z;
  for (int i = 0; i < 11; i++)
    passes[i] = nodes[i] = 0;
  Sums base;
  for (int i = 0; i < 4; i++)
    base.append(i);
  auto pool = base.choices(4, full, weight(4));
  int count = 0;
  for (int x; (x = pool.take()) >= 0;) {
    count++;
    site[4] = x;
    Sums r = base;
    r.append(4);
    extend(r, 5, pool);
    if (z != 121) {
      if (x != 121)
        exit(1);
      break;
    }
    int a = x % 11, b = x / 11 % 11, c = x / 121;
    int u[] = {(34 - a - b - c) % 11, a, b, c};
    sort(u, u + 4);
    do {
      pool.remove(u[1] + 11 * u[2] + 121 * u[3]);
    } while (next_permutation(u, u + 4));
  }
  if (!count || passes[goal])
    exit(4);
  printf("%d %d", z, count);
  for (int i = 6; i <= goal; i++)
    printf(" %lld %lld", nodes[i], passes[i]);
  puts("");
  fflush(stdout);
}
void run() {
  for (int x = 0; x < 1331; x++)
    for (int k = 0; k < 11; k++)
      scaled[k][x] = mul[k][x % 121] + 121 * ((x / 121 * k) % 11);
  for (auto &a : full.a)
    a = all;
  for (int z : {12, 13, 14, 121})
    spatial(z);
}
} // namespace spatial
namespace geom {
// Entries 0..5, 6..11 and 12..17 are the three kinds of selection.
// Entry 18+k bounds the size of the k-sumset, with size 0 unavailable.
using Sig = array<int, 29>;
struct Choice {
  int e, t, f, b;
  Sig v;
};
struct Table {
  vector<Choice> rows[19];
  Sig upper[19];
  void read() {
    int count;
    if (scanf("%d", &count) != 1 || count <= 0)
      exit(2);
    while (count--) {
      int m;
      Choice q;
      if (scanf("%d%d%d%d%d", &m, &q.e, &q.t, &q.f, &q.b) != 5 || m < 3 ||
          m > 18)
        exit(2);
      for (int &v : q.v)
        if (scanf("%d", &v) != 1)
          exit(2);
      if (rows[m].empty())
        upper[m] = q.v;
      for (int j = 0; j < 29; j++)
        upper[m][j] = max(upper[m][j], q.v[j]);
      rows[m].push_back(q);
    }
    for (int m = 3; m <= 18; m++)
      if (rows[m].empty())
        exit(2);
  }
} tables[2];
const Table *tab;
int mass[11], ht[11], lim;
bool occupied[11];
using Plan = array<unsigned char, 11>;
Plan x;
vector<Plan> ranks[12], sizes[12];
const Sig *s[11];
int suffix[12][12];
int ell, cutoff;
ll stages[4], nodes[4];
int stage;
void rank_plans(int i, int need, int u, int odd, int credit) {
  if (!need) {
    Plan p = x;
    if (odd < 0 && occupied[(11 - u % 11) % 11]) {
      for (int j = 0; j < i; j++)
        if (p[j] && (ht[j] + u) % 11 == 0) {
          auto &v = tab->upper[mass[j]];
          credit += v[p[j] + 12] - v[p[j]];
          p[j] += 12;
        }
    } else if (odd != 0 || u % 11)
      return;
    if (credit >= 10)
      ranks[i].push_back(p);
    return;
  }
  if (i == lim || need > 5 * (lim - i))
    return;
  for (int a = min(5, need); a >= 0; a--)
    for (int b = 0; b <= int(a && odd > 0); b++) {
      int j = a + 6 * b;
      auto &v = tab->upper[mass[i]];
      if (v[j] < 0 && (odd >= 0 || v[a + 12] < 0))
        continue;
      x[i] = j;
      rank_plans(i + 1, need - a, u + ht[i] * a, odd - b, credit + v[j]);
    }
}
void size_plans(int i, int rest, int u, int acc, int lines) {
  if (i == lim)
    return;
  auto &q = tab->upper[mass[i]];
  for (int k = min(rest, 10); k >= 0; k--) {
    int v = q[k + 18] - 1;
    if (v < 0)
      continue;
    int w = (u + ht[i] * k) % 11;
    x[i] = k + 18;
    int t = acc + v, l = lines + v / 11;
    if (t >= 120 && l >= 10 && k &&
        (suffix[i + 1][rest - k] >> (w ? 11 - w : 0) & 1))
      sizes[i + 1].push_back(x);
    if (rest > k)
      size_plans(i + 1, rest - k, w, t, l);
  }
}
void padding() {
  suffix[11][0] = 1;
  for (int i = 10; i >= 0; i--) {
    for (int j = 0; j <= 11; j++) {
      int mask = 0;
      for (int a = 0; a <= min(j, mass[i]); a++) {
        int rot = a * ht[i] % 11, y = suffix[i + 1][j - a];
        mask |= (y << rot) | (y >> (11 - rot));
      }
      suffix[i][j] = mask & 2047;
    }
  }
}
bool visit(int i, int e, int t, int f, int b) {
  nodes[stage]++;
  if (ell == 3) {
    if (e > 12 || t > 7 || f > 6 || b > 20)
      return false;
  } else {
    if (e > 11 || t > 7 || f > 4 || b > 15)
      return false;
    if (t > 5 && (b > 9 || cutoff >= 137))
      return false;
    // In the fine table f counts actual anchors. The differences
    // are therefore lower bounds for counts of light piles.
    if (stage >= 2 && (t-f > 3 || b-f > 11 ||
        (t-f >= 2 && (b-f > 5 || cutoff >= 137))))
      return false;
  }
  for (const auto &p : sizes[i]) {
    int cost = 0, proj = 0, j = 0;
    for (; j < i; j++) {
      int w = (*s[j])[p[j]] - 1;
      if (w < 0)
        break;
      cost += w;
      proj += w / 11;
    }
    if (j == i && cost >= 120 && proj >= 10)
      return false;
  }
  for (const auto &p : ranks[i]) {
    int credit = 0, j = 0;
    for (; j < i; j++) {
      int v = (*s[j])[p[j]];
      if (v < 0)
        break;
      credit += v;
    }
    if (j == i && credit >= 10)
      return false;
  }
  if (i == lim)
    return true;
  for (const auto &a : tab->rows[mass[i]]) {
    s[i] = &a.v;
    if (visit(i + 1, e + a.e, t + a.t, f + a.f, b + a.b))
      return true;
  }
  return false;
}
void test(const int *q, const int *z, int price) {
  cutoff = price;
  array<int, 11> order;
  for (int i = 0; i < 11; i++) {
    order[i] = i;
    occupied[z[i]] = q[i] > 0;
  }
  sort(order.begin(), order.end(),
       [&](int i, int j) { return q[i] == q[j] ? i < j : q[i] > q[j]; });
  for (int i = 0; i < 11; i++) {
    mass[i] = q[order[i]];
    ht[i] = z[order[i]];
  }
  int len = 0;
  while (len < 11 && mass[len] >= 7)
    len++;
  for (stage = 0; stage <= 3; stage++) {
    if (!stage && len <= 4)
      continue;
    for (int i = 0; i <= 11; i++) {
      ranks[i].clear();
      sizes[i].clear();
    }
    lim = stage ? len : 4;
    if (stage == 3)
      while (lim < 11 && mass[lim] >= 3)
        lim++;
    tab = &tables[stage >= 2];
    if (stage == 1)
      padding();
    if (stage)
      size_plans(0, 11, 0, 0, 0);
    rank_plans(0, 10, 0, -1, 0);
    rank_plans(0, 11, 0, 2, 0);
    if (!visit(0, 0, 0, 0, 0)) {
      stages[stage]++;
      return;
    }
  }
  fprintf(stderr, "Unresolved price cutoff %d, mass word", price);
  for (int i = 0; i < 11; i++)
    fprintf(stderr, " %d", q[i]);
  fprintf(stderr, "\n");
  exit(3);
}
} // namespace geom
namespace trace {
int n, b, e, T, M;
ll B, K, lowsq;
ll nbad;
int c[11], s[11], z[11];
int q[11];
ll ct = 0;
ll suf[12][100][5][5];
using rows = array<array<ll, 11>, 12>;
// Direct-mapped cache. A collision recomputes and overwrites the entire entry.
const int slots = 32749;
rows cache[slots];
ll keys[slots];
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
  int pos = v % slots;
  rows &r = cache[pos];
  if (keys[pos] != v) {
    keys[pos] = v;
    r = {};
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
    int cutoff = (int)(((__int128)B * D / (-H) + n * n - 1) / 1331);
    nbad++;
    geom::test(q, z, cutoff);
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
  if (scanf("%d%d%d", &n, &T, &M) != 3 || (n != 67 && n != 73))
    exit(1);
  for (int i = 0; i < 11; i++)
    if (scanf("%d%d%d", z + i, c + i, s + i) != 3)
      exit(1);
  geom::ell = n == 67 ? 4 : 3;
  geom::tables[0].read();
  geom::tables[1].read();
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

  printf("%lld %lld", ct, nbad);
  for (ll x : geom::stages)
    printf(" %lld", x);
  puts("");
}
} // namespace trace

int main() {
  int task;
  if (scanf("%d", &task) != 1)
    return 1;
  if (task == 1) {
    init();
    binary::run();
    weights::run();
  } else if (task == 2) {
    init();
    spatial::run();
  } else if (task == 3)
    trace::solve();
  else
    return 1;
}

"""


def build(temp):
    root = Path(temp)
    file = root.joinpath("verify.cpp")
    exe = root.joinpath("verify")
    file.write_text(NATIVE, encoding="utf8")
    # MacPorts alternative for a machine with no working xcrun driver.
    llvm = Path("/opt/local/libexec/llvm-14/bin")
    sdk = Path("/Library/Developer/CommandLineTools/SDKs/MacOSX12.1.sdk")
    if sys.platform == "darwin" and all(
        p.exists() for p in [llvm.joinpath("clang++"), llvm.joinpath("ld64.lld"), sdk]
    ):
        obj = root.joinpath("verify.o")
        subprocess.run(
            [
                llvm.joinpath("clang++"),
                "-O3",
                "-std=c++17",
                "-arch",
                "arm64",
                "-isysroot",
                sdk,
                "-c",
                file,
                "-o",
                obj,
            ],
            check=True,
        )
        subprocess.run(
            [
                llvm.joinpath("ld64.lld"),
                "-arch",
                "arm64",
                "-platform_version",
                "macos",
                "12.1",
                "12.1",
                "-syslibroot",
                sdk,
                "-o",
                exe,
                obj,
                "-lc++",
                "-lSystem",
            ],
            check=True,
        )
    else:
        subprocess.run(["c++", "-O3", "-std=c++17", file, "-o", exe], check=True)
    return exe


def run(exe, rows):
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    output = subprocess.run(
        [exe], input=data, text=True, stdout=subprocess.PIPE, check=True
    ).stdout
    return [tuple(map(int, line.split())) for line in output.splitlines()]


def tasks():
    for m in range(4, 19):
        for h, u, t, f in profiles(m):
            if h < 2:
                continue
            e = f + t
            if (
                h <= 6
                or h == 7
                and t >= 2
                or m >= 17
                or m == 16
                and e >= 1
                or m == 15
                and e >= 3
            ):
                yield 0, f, t - f, u - t, h - u, 1
            elif h == 7 and (u >= 4 or t >= 1) or h <= 9 and t >= 2 and m >= 14:
                yield 0, f, t - f, u - t, h - u, 0
            for a in range(1, min(f, 4) + 1):
                if m - 4 * a <= [0, 14, 10, 5, 0][a] and (a >= 2 or h <= 7 or m >= 15):
                    yield a, f - a, t - f, u - t, h - u, 1


def horizontal(lines):
    # Entry k=0,1,...,5 in each of the first three ranges corresponds to
    # k at degree 2k, k at degree 2k-1, or k+1 at degree 2k.
    def blank():
        return ([0] + [-1] * 5) * 3 + [1] + [0] * 10

    def put(s, k, d, dim):
        for loss, offset in enumerate((0, 6, 11)):
            j = 2 * k - loss
            if 0 < j <= d:
                s[offset + k] = max(s[offset + k], min(j, dim - 1))

    def append(a, f, c, d, w, s):
        data.append(((a, f, c + f, d + c + f, w + d + c + f), s))

    data = []
    it = iter(lines)
    for h in range(7, 13):
        for u in range(min(h, 16 - h) + 1):
            l, d, n, *v = next(it)
            check((h, u) == (l, d) and len(v) == 8, "two layers")
            r = blank()
            r[20:25] = v[:5]
            for k, y in enumerate(v[5:], 2):
                put(r, k, 2 * k, y)
            append(0, 0, 0, u, h - u, r)
    for task in tasks():
        a, f, c, d, w, count, *row = next(it)
        check(task[:5] == (a, f, c, d, w) and len(row) == 28, "weighted table")
        if not count:
            continue
        r = blank()
        r[19:] = row[:10]
        i = 10
        for k in range(1, 6):
            for j in range(max(1, 2 * k - 2), min(10, 2 * k + 1) + 1):
                put(r, k, j, row[i])
                i += 1
        append(a, a + f, c, d, w, r)
    check(next(it, None) is None, "extra tables")

    tables = {}
    for m in range(3, 19):
        for h, u, t, f in profiles(m):
            for a in range(min(4, f) + 1):
                key = (a, f, t, u, h)
                r = blank()
                full = m + 6 * a
                for k in range(1, 11):
                    r[18 + k] = int(k <= full)
                r[19] = h

                for small, v in data:
                    if all(i <= j for i, j in zip(small, key)):
                        r = list(map(max, zip(r, v)))
                for k in range(1, 6):
                    r[6 + k] = max(r[6 + k], min(2 * k - 1, r[k]))
                    if k < 5:
                        r[12 + k] = max(r[12 + k], min(2 * k, r[7 + k]))
                # Fix one occurrence first. All higher selection ranks are preserved by translation.
                for small in [
                    z
                    for z in tables
                    if sum(z[1:]) == m - 1 and all(i <= j for i, j in zip(z, key))
                ]:
                    v = tables[small]
                    for k in range(1, 6):
                        r[12 + k] = max(r[12 + k], v[k])
                for k in range(1, 6):
                    for shift, off in enumerate((0, 6, 11)):
                        j = 2 * k - shift
                        if j > 0:
                            y = r[k + off] + 1
                            r[18 + k] = max(r[18 + k], (j + 1) * y - y * (y - 1) // 2)
                for k in range(1, 11):
                    if 0 <= full - k <= 10:
                        r[18 + k] = max(r[18 + k], r[18 + full - k])
                tables[key] = r
    return tables


def rules(n, tables, coarse):
    groups = {}
    for (a, f, t, u, h), r in tables.items():
        m = f + t + u + h
        if n == 67 and (a != f or t - f > 3):
            continue
        if n == 73 and (a > 3 or f - a > 3):
            continue
        key = (m, f + t) if coarse else (m, f, t, u)
        groups.setdefault(key, []).append((f + t, t, f, u, *r))
    for key in sorted(groups):
        yield (key[0], *map(min, zip(*groups[key])))


def boundary():
    # Exact ranges of the residual lists. All weights refer to nonanchors.
    lower_d = {(1, 2): 14, (1, 3): 1, (2, 0): 14, (2, 1): 1, (2, 2): 0, (3, 0): 0}
    three = {
        (a, c, d, 61 - 4 * a - 3 * c - 2 * d)
        for (a, c), lo in lower_d.items()
        for d in range(lo, 18 - a - c)
    }
    four = {(0, c, d, 51 - 3 * c - 2 * d) for c in range(4) for d in range(12 - c)}
    check((len(three), len(four)) == (59, 42), "residual lists")
    kept = []
    for a, c, d, w in four:
        check(w >= 0 and c + d + w >= 37, "minimum support")
        if c <= 1 or c + d <= 5:
            kept.append((a, c, d, w))
    check(len(kept) == 30, "four-anchor split")
    peaks = []
    for L, profiles_here in ((3, three), (4, kept)):
        seen = []
        for a, c, d, w in profiles_here:
            f = L + a
            t = f + c
            u = t + d
            n = 91 - 6 * L
            M = 16 * f + 9 * c + 4 * d + w
            check(min(a, c, d, w) >= 0 and 4 * f + 3 * c + 2 * d + w == n, "length")
            check(M == n + 6 * f + 4 * t + 2 * u, "second moment")
            if L == 3:
                check(
                    f <= 6 and t <= 7 and u <= 20 and f + t <= 12 and a <= 3, "triangle"
                )
            else:
                check(f == 4 and t <= 7 and f + t <= 11 and u <= 15, "four")
                if t > 5:
                    check(u <= 9 and M <= 137, "two or more triples")
            seen.append(M)
        peaks.append(max(seen))
    check(peaks == [173, 141], peaks)
    print(
        "Boundary 59 and 4 x 42. After spatial test 59 and 4 x 30. Moment bounds",
        *peaks,
        flush=True,
    )


def check_spatial(exe):
    result = run(exe, [(2,)])
    expected = [
        (12, 1, 703, 0, 183199, 42530, 2819708, 45043, 1403563, 1658, 35765, 0),
        (13, 1, 609, 0, 119495, 26171, 1846181, 21701, 658487, 823, 17944, 0),
        (14, 1, 597, 0, 111685, 25344, 1793490, 21281, 649020, 816, 18067, 0),
        (121, 55, 9634, 0, 1168168, 233314, 11736899, 195430, 6136437, 8998, 162995, 0),
    ]
    check(result == expected, ("spatial counts", result))
    for row in result:
        print("Spatial", *row, flush=True)


def check_planar(exe):
    tests = list(tasks())
    check(len(tests) == 582 and len(MAXIMA) == 52, "planar inputs")
    rows = run(exe, [(1,), *tests])
    check(len(rows) == 625, "missing profiles")
    a = sum(v[2] for v in rows[:43])
    b = sum(v[5] for v in rows[43:])
    c = sum(v[5] > 0 for v in rows[43:])
    check((a, b, c) == (17108944, 42008285, 559), ("planar counts", a, b, c))
    print("Two layers and weighted profiles", a, b, c, flush=True)
    tables = horizontal(rows)
    for (a, f, t, u, h), v in tables.items():
        check(
            len(v) == 29 and v[0] == v[6] == v[12] == 0 and v[18] == 1, "score layout"
        )
        check(all(0 <= x <= 121 for x in v[18:]), "cardinality range")
        for k in range(1, 6):
            for offset in (0, 6, 12):
                check(-1 <= v[k + offset] <= 2 * k - int(offset == 6), "credit range")
    return tables


def check_sector(exe, tables, n, M, Q, leaf_count, negative_count):
    K = spectral(n, M, Q)
    data = [(3,), (n, Q, M), *coefficients()]
    for coarse in (True, False):
        scores_here = list(rules(n, tables, coarse))
        check(
            len(scores_here)
            == {(67, True): 85, (67, False): 379, (73, True): 86, (73, False): 402}[
                n, coarse
            ],
            "table length",
        )
        data += [(len(scores_here),), *scores_here]
    result = run(exe, data)
    check(len(result) == 1 and len(result[0]) == 6, "sector output")
    leaves, negative, *stages = result[0]
    check((leaves, negative) == (leaf_count, negative_count), result)
    check(min(stages) >= 0 and sum(stages) == negative, "unresolved words")
    print(
        "Mass, moment, K, Q, leaves, negative, four exclusion counts",
        n,
        M,
        K,
        Q,
        *result[0],
        flush=True,
    )


def main():
    audit()
    check(os.environ["OMP_NUM_THREADS"] == "1", "serial setting")
    binary = list(product(range(2), repeat=3))
    check(len(binary) == 8 and all(
        (all((i+j) % 2 == 0 for i,j in zip(x,y))) == (x == y)
        for x in binary for y in binary), "binary pairs")
    print("Binary exception  s=9  eta=8", flush=True)
    lower()
    downsets()
    with TemporaryDirectory() as tmp:
        exe = build(tmp)
        check_spatial(exe)
        boundary()
        tables = check_planar(exe)
        check_sector(exe, tables, 67, 141, 36, 161069853, 1259441)
        check_sector(exe, tables, 73, 173, 40, 105683246, 767073)
    print("PASS  C_11^3  s=91  eta=81  using the planar and anchor bounds")


if __name__ == "__main__":
    main()
