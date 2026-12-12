"""Exact planar, spatial and projection bounds for eleven-term zero sums."""

import ast
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, isqrt, prod
from pathlib import Path
import multiprocessing
import os

# Integer subset recurrences and the planar and high-core certificates.


def check(ok, message):
    if not ok:
        raise ValueError(message)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


# Native arbitrary-precision population count where the interpreter provides it.
pop = getattr(int, "bit_count", lambda mask: bin(mask).count("1"))

if hasattr(int, "bit_count"):
    pop = int.bit_count


class Space:
    """Base-p bit indices, with the low digit first. Rows store negative sums."""

    def __init__(self, p, dim):
        self.p = p
        self.size = p**dim
        self.strides = tuple(p**j for j in range(dim))
        self.full = (1 << self.size) - 1
        self.zero = (1,) + (0,) * (p - 1)
        self.bit = [1 << i for i in range(self.size)]
        self.coords = [
            tuple(i // s % p for s in self.strides) for i in range(self.size)
        ]
        self.mul = [
            [sum((k * a % p) * s for a, s in zip(u, self.strides)) for u in self.coords]
            for k in range(p)
        ]
        self.moves = [[] for _ in self.coords]
        self.dilations = [[] for _ in range(p)]
        for j, stride in enumerate(self.strides):
            masks = [0] * p
            for i, v in enumerate(self.coords):
                masks[v[j]] |= self.bit[i]
            steps = {}
            for k in range(1, p):
                high = sum(masks[p - k :])
                steps[k] = self.full ^ high, high, k * stride, (p - k) * stride
                offsets = [((k * i % p) - i) * stride for i in range(p)]
                self.dilations[k].append(
                    (
                        [(m, d) for m, d in zip(masks, offsets) if d >= 0],
                        [(m, -d) for m, d in zip(masks, offsets) if d < 0],
                    )
                )
            for i, v in enumerate(self.coords):
                if v[j]:
                    self.moves[i].append(steps[v[j]])

    def shift(self, mask, x):
        for lo, hi, left, right in self.moves[x]:
            mask = ((mask & lo) << left) | ((mask & hi) >> right)
        return mask

    def dilate(self, mask, k):
        if k == 1 or not mask:
            return mask
        for positive, negative in self.dilations[k]:
            result = 0
            for bits_at_digit, d in positive:
                result |= (mask & bits_at_digit) << d
            for bits_at_digit, d in negative:
                result |= (mask & bits_at_digit) >> d
            mask = result
        return mask

    def capacity(self, rows, x, limit):
        for j in range(1, limit + 1):
            if rows[self.p - j] & self.bit[self.mul[j][x]]:
                return j - 1
        return limit

    def add_one(self, rows, x):
        return (1,) + tuple(
            a | self.shift(b, self.mul[-1][x]) for a, b in zip(rows[1:], rows)
        )

    def seed(self, anchors):
        rows = self.zero
        for x in anchors:
            check(
                self.capacity(rows, x, self.p - 1) == self.p - 1,
                "illegal saturated seed",
            )
            ss = list(rows)
            for j in range(1, self.p):
                ss[j] |= self.shift(ss[j - 1], self.mul[-1][x])
            rows = tuple(ss)
        return rows

    def insert(self, sums, x, weight):
        # The attainable numbers of new copies form [0, done] after each update.
        rows = list(sums)
        done = 0
        while done < weight:
            step = min(weight - done, done + 1)
            minus = self.mul[-step][x]
            rows[step:] = [a | self.shift(b, minus) for a, b in zip(rows[step:], rows)]
            done += step
        return tuple(rows)

    def sequence(self, sites, compressed=True):
        """Direct full test, independently of any search or coloring."""
        rows = self.zero
        if len({x for x, m in sites}) != len(sites):
            return None
        for x, m in sites:
            if not 0 < m < self.p:
                return None
            if any(
                rows[self.p - j] & self.bit[self.mul[j][x]] for j in range(1, m + 1)
            ):
                return None
            rows = self.insert(rows, x, m)
        if compressed:
            for x, m in sites:
                if m == self.p - 1:
                    continue
                if m > (self.p - 3) // 2 or rows[m + 1] & self.bit[self.mul[-m - 1][x]]:
                    return None
        return rows

    def layers(self, rows, centers, available):
        """Layer j contains sites at which exactly j fresh copies are admissible."""
        last = self.full
        result = []
        for j, allowed in enumerate(available, 1):
            last &= allowed
            if last:
                bad = rows[self.p - j]
                for a, m in centers:
                    if j <= m + 1:
                        bad |= self.shift(rows[m + 1 - j], self.mul[m + 1][a])
                last &= ~self.dilate(bad, pow(j, -1, self.p))
                last &= ~self.dilate(rows[j + 1], pow(-j - 1, -1, self.p))
            result.append(last)
        return tuple(result)


@lru_cache(None)
def line_orbits(p=11):
    g = space(p, 1)
    weights = tuple(range(1, (p - 3) // 2 + 1)) + (p - 1,)
    orbits = set()
    # Include every support size. The AP check proves the size-four cutoff.
    for k in range(1, p + 1):
        for xs in combinations(range(p), k):
            if k >= 2 and xs[:2] != (0, 1):
                continue
            if any((2 * a - b) % p in xs for a in xs for b in xs if b != a):
                continue
            check(k <= 4, "five progression-free line sites")
            for ws in product(weights, repeat=k):
                if k >= 2 and (ws[0] < ws[1] or any(m > ws[1] for m in ws[2:])):
                    continue
                sites = tuple(zip(xs, ws))
                if g.sequence(sites) is not None:
                    orbits.add(
                        min(
                            tuple(sorted(((a * x + b) % p, m) for x, m in sites))
                            for a in range(1, p)
                            for b in range(p)
                        )
                    )
    return sorted(orbits)


def light_search(
    g,
    anchors,
    fixed,
    maximum,
    need,
    excluded=0,
    cuts=(),
    stack_caps=(),
    first_cut=False,
    quotas=(),
):
    """Seek 'need' additional occurrences beyond the fixed piles. All coordinates and inverse scalars use the supplied prime."""
    p = g.p
    half = (p + 1) // 2
    sites = tuple((x, p - 1) for x in anchors) + fixed
    rows = g.sequence(sites)
    if rows is None:
        return False
    occupied = sum(g.bit[x] for x, m in sites)
    initial = stack_caps or (g.full,) * maximum
    root = g.layers(rows, fixed, tuple(row & ~(excluded | occupied) for row in initial))
    if not root[0]:
        return need <= 0
    size = root[0].bit_length()
    layer_mask = (1 << size) - 1
    unit = sum(1 << (j * size) for j in range(maximum))

    piles = [unit << x for x in range(size)]

    def repeat(row):
        row &= layer_mask
        if maximum == 4:
            twice = row | (row << size)
            return twice | (twice << (2 * size))
        if maximum == 3:
            return row | (row << size) | (row << (2 * size))
        if maximum == 2:
            return row | (row << size)
        return row * unit

    def stack(layers):
        return sum(row << (j * size) for j, row in enumerate(layers))

    cache = {}

    def neighbors(i):
        if i not in cache:
            rank, x = divmod(i, size)
            j = rank + 1
            after = g.layers(g.insert(rows, x, j), fixed + ((x, j),), root)
            bit = g.bit[x]
            cache[i] = stack(
                tuple((new & ~bit) | (old & bit) for new, old in zip(after, root))
            )
        return cache[i]

    def visit(sums, centers, mask, left, depth, flat_cuts, limits):
        if limits:
            for rank, c in enumerate(limits):
                if c == 0:
                    mask &= ~(layer_mask << (rank * size))
            if (
                sum(
                    min(c, pop((mask >> (rank * size)) & layer_mask))
                    for rank, c in enumerate(limits)
                )
                < left
            ):
                return False
        if left <= 0:
            return True
        if depth >= 2:
            layers = tuple((mask >> (j * size)) & layer_mask for j in range(maximum))
            mask = stack(g.layers(sums, centers, layers))
        for flat, cap in flat_cuts:
            if cap < 0:
                return False
            if cap == 0:
                mask &= ~flat
        size_all = pop(mask)
        if size_all < left:
            return False
        active, volume, demand = mask, size_all, left
        for flat, cap in flat_cuts:
            outside_need = left - cap
            if outside_need <= 0:
                continue
            outside = mask & ~flat
            count = pop(outside)
            if count < outside_need:
                return False
            if count * demand < volume * outside_need:
                active, volume, demand = outside, count, outside_need
        if first_cut and depth == 0:
            flat, cap = flat_cuts[0]
            active, demand = mask & ~flat, left - cap
        if depth:
            bad = []
            for j in (2, 3, 4):
                forbidden = sums[p - j]
                for a, m in centers:
                    if j <= m + 1:
                        forbidden |= g.shift(sums[m + 1 - j], g.mul[m + 1][a])
                bad.append(forbidden)
            pair, mixed, both = bad
            half_mixed, half_both = g.dilate(mixed, half), g.dilate(both, half)
            half_sites = sum(g.bit[g.mul[half][x]] for x in anchors)
            half_sites |= sum(g.bit[g.mul[half][x]] for x, m in centers)
            common, higher = {}, {}

        order, colors = [], []
        color = 0
        while active:
            choices = active
            color += 1
            while choices:
                bit = choices & -choices
                i = bit.bit_length() - 1
                active ^= bit
                rest = choices ^ bit
                choices = rest & ~neighbors(i)
                if depth and rest:
                    rank, x = divmod(i, size)
                    if x not in common:
                        conflict = (
                            g.shift(pair, g.mul[-1][x])
                            | g.shift(sums[1], g.mul[2][x])
                            | g.shift(half_sites, g.mul[half][x])
                        )
                        mixed_mask = (
                            g.shift(half_mixed, g.mul[-half][x]) if maximum > 1 else 0
                        )
                        common[x] = repeat(conflict) | (
                            repeat(mixed_mask) ^ (mixed_mask & layer_mask)
                        )
                    conflict = common[x]
                    if rank:
                        if x not in higher:
                            both_mask = g.shift(half_both, g.mul[-1][x])
                            higher[x] = repeat(g.shift(mixed, g.mul[-2][x])) | (
                                repeat(both_mask) ^ (both_mask & layer_mask)
                            )
                        conflict |= higher[x]
                    choices |= rest & conflict & ~piles[x]
                order.append(i)
                colors.append(color)

        for i, bound in zip(reversed(order), reversed(colors)):
            if bound < demand:
                break
            if not (mask >> i) & 1:
                continue
            smallest, x = divmod(i, size)
            pile = piles[x]
            other = mask & ~pile
            for rank in range(smallest, maximum):
                vertex = rank * size + x
                if not (mask >> vertex) & 1:
                    break
                count = rank + 1
                if count >= left or visit(
                    g.insert(sums, x, count),
                    centers + ((x, count),),
                    other & neighbors(vertex),
                    left - count,
                    depth + 1,
                    tuple(
                        (f, c - count if f & g.bit[x] else c)
                        for f, c in flat_cuts
                        if c < left
                    ),
                    tuple(c - (j < count) for j, c in enumerate(limits)),
                ):
                    return True
            # A completion skipping this increment also skips all higher ones at x.
            mask &= ~(pile & ~((1 << i) - 1))
        return False

    return visit(
        rows,
        fixed,
        stack(root),
        need,
        0,
        tuple((repeat(f), c) for f, c in cuts),
        quotas,
    )


PLANAR_WITNESSES = {
    0: (
        (
            (0, 1),
            (1, 1),
            (3, 1),
            (4, 1),
            (11, 1),
            (12, 1),
            (14, 1),
            (15, 1),
            (51, 1),
            (52, 1),
            (84, 1),
            (85, 1),
            (95, 1),
            (96, 1),
            (62, 1),
            (63, 1),
        ),
        (
            (0, 2),
            (1, 2),
            (11, 1),
            (116, 1),
            (93, 1),
            (108, 1),
            (111, 1),
            (91, 1),
            (103, 1),
            (97, 1),
            (98, 1),
            (87, 1),
            (81, 1),
            (17, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 2),
            (9, 2),
            (11, 2),
            (64, 1),
            (96, 1),
            (61, 1),
            (88, 1),
            (77, 1),
            (45, 1),
            (20, 1),
            (17, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 2),
            (9, 2),
            (11, 2),
            (13, 2),
            (64, 1),
            (59, 1),
            (49, 1),
            (52, 1),
            (42, 1),
            (16, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 2),
            (9, 2),
            (11, 2),
            (13, 2),
            (39, 2),
            (52, 1),
            (44, 1),
            (42, 1),
            (16, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 2),
            (9, 2),
            (11, 2),
            (12, 2),
            (80, 2),
            (86, 2),
            (75, 1),
            (16, 1),
        ),
        ((0, 1), (1, 2), (3, 2), (11, 2), (12, 2), (28, 2), (37, 2), (39, 2), (47, 1)),
        ((0, 2), (1, 2), (11, 2), (12, 2), (26, 2), (30, 2), (114, 2), (118, 2)),
        (
            (0, 1),
            (1, 1),
            (3, 1),
            (4, 3),
            (11, 1),
            (109, 1),
            (108, 1),
            (113, 1),
            (63, 1),
            (89, 1),
            (55, 1),
            (54, 1),
            (47, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 2),
            (9, 3),
            (11, 2),
            (111, 1),
            (87, 1),
            (81, 1),
            (70, 1),
            (68, 1),
            (65, 1),
            (13, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 2),
            (9, 3),
            (11, 2),
            (13, 2),
            (107, 1),
            (92, 1),
            (105, 1),
            (91, 1),
            (87, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 2),
            (9, 3),
            (11, 2),
            (13, 2),
            (39, 2),
            (71, 1),
            (62, 1),
            (29, 1),
        ),
        (
            (0, 3),
            (1, 3),
            (11, 1),
            (109, 1),
            (101, 1),
            (108, 1),
            (77, 1),
            (100, 1),
            (87, 1),
            (39, 1),
            (35, 1),
            (18, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 3),
            (9, 3),
            (11, 2),
            (109, 1),
            (105, 1),
            (96, 1),
            (94, 1),
            (90, 1),
            (20, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 3),
            (9, 3),
            (11, 2),
            (13, 2),
            (105, 1),
            (90, 1),
            (95, 1),
            (88, 1),
        ),
        ((0, 1), (1, 3), (3, 3), (11, 2), (13, 2), (59, 2), (69, 2), (87, 1), (56, 1)),
        ((0, 3), (1, 3), (11, 2), (12, 2), (26, 2), (63, 2), (81, 2), (78, 1)),
        (
            (0, 1),
            (1, 1),
            (3, 3),
            (9, 3),
            (11, 3),
            (107, 1),
            (111, 1),
            (94, 1),
            (97, 1),
            (85, 1),
        ),
        ((0, 1), (1, 3), (3, 3), (11, 3), (13, 2), (78, 2), (68, 1), (57, 1), (47, 1)),
        ((0, 1), (1, 3), (3, 3), (11, 3), (12, 2), (79, 2), (80, 2), (57, 1)),
        ((0, 1), (1, 3), (3, 3), (11, 3), (36, 3), (56, 1), (31, 1), (26, 1), (24, 1)),
        ((0, 1), (1, 1), (3, 3), (9, 3), (11, 3), (57, 3), (17, 2), (80, 1)),
        ((0, 3), (1, 3), (11, 3), (12, 3), (39, 2), (59, 2), (63, 2)),
        ((0, 1), (1, 3), (3, 3), (11, 3), (14, 3), (64, 3), (75, 2)),
        ((0, 3), (1, 3), (11, 3), (13, 3), (91, 3), (94, 3)),
        (
            (0, 1),
            (1, 1),
            (3, 1),
            (9, 4),
            (11, 1),
            (109, 1),
            (99, 1),
            (107, 1),
            (88, 1),
            (93, 1),
            (91, 1),
            (42, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 2),
            (9, 4),
            (11, 2),
            (113, 1),
            (98, 1),
            (97, 1),
            (95, 1),
            (85, 1),
            (20, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 2),
            (9, 4),
            (11, 2),
            (13, 2),
            (111, 1),
            (87, 1),
            (82, 1),
            (59, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 3),
            (9, 4),
            (11, 1),
            (108, 1),
            (107, 1),
            (105, 1),
            (111, 1),
            (104, 1),
            (91, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 3),
            (9, 4),
            (11, 2),
            (111, 1),
            (98, 1),
            (92, 1),
            (94, 1),
            (88, 1),
        ),
        ((0, 1), (1, 1), (3, 3), (9, 4), (11, 2), (16, 2), (68, 2), (65, 1), (20, 1)),
        ((0, 1), (1, 3), (4, 4), (11, 2), (14, 2), (35, 2), (60, 2), (25, 1)),
        ((0, 3), (1, 4), (11, 2), (12, 2), (27, 2), (28, 2), (116, 2)),
        ((0, 1), (1, 1), (3, 3), (9, 4), (11, 3), (12, 2), (52, 1), (18, 1), (16, 1)),
        ((0, 1), (1, 1), (3, 3), (9, 4), (11, 3), (12, 2), (74, 2), (59, 1)),
        ((0, 3), (1, 4), (11, 3), (12, 3), (40, 2), (50, 2), (39, 1)),
        ((0, 1), (1, 3), (3, 4), (11, 3), (12, 3), (63, 3), (81, 1)),
        ((0, 3), (1, 4), (11, 3), (12, 3), (40, 3), (50, 2)),
        (
            (0, 4),
            (1, 4),
            (11, 1),
            (109, 1),
            (39, 1),
            (33, 1),
            (30, 1),
            (29, 1),
            (18, 1),
            (13, 1),
        ),
        ((0, 4), (1, 4), (11, 2), (12, 2), (27, 2), (116, 1), (30, 1), (26, 1)),
        (
            (0, 4),
            (1, 4),
            (11, 3),
            (74, 1),
            (65, 1),
            (64, 1),
            (107, 1),
            (31, 1),
            (20, 1),
        ),
        ((0, 4), (1, 4), (11, 3), (58, 2), (69, 2), (70, 2), (13, 1)),
        ((0, 1), (1, 1), (3, 3), (9, 4), (11, 1), (12, 1), (14, 3), (20, 4)),
        ((0, 4), (1, 4), (11, 3), (12, 3), (116, 2), (39, 1), (29, 1)),
        ((0, 4), (1, 4), (11, 3), (12, 3), (68, 2), (76, 2)),
        ((0, 4), (1, 4), (11, 3), (12, 3), (50, 3), (40, 1)),
        ((84, 4), (118, 4), (4, 4), (98, 1), (19, 1), (39, 1), (102, 1), (107, 1)),
        ((0, 4), (1, 4), (11, 4), (12, 2), (76, 2), (79, 1), (69, 1)),
        ((0, 4), (1, 4), (11, 4), (16, 2), (61, 2), (67, 2)),
        ((0, 4), (1, 4), (11, 4), (12, 3), (28, 2), (116, 1)),
        ((113, 4), (20, 4), (98, 4), (115, 4), (83, 1), (24, 1)),
        ((97, 4), (79, 4), (16, 4), (48, 4), (69, 4)),
    ),
    1: (
        (
            (0, 1),
            (1, 2),
            (3, 10),
            (11, 1),
            (12, 1),
            (102, 1),
            (43, 1),
            (31, 1),
            (26, 1),
            (15, 1),
            (14, 1),
        ),
        (
            (0, 1),
            (1, 2),
            (3, 10),
            (11, 2),
            (13, 2),
            (115, 1),
            (76, 1),
            (69, 1),
            (68, 1),
            (21, 1),
        ),
        (
            (0, 1),
            (1, 1),
            (3, 3),
            (9, 10),
            (11, 2),
            (12, 1),
            (36, 1),
            (33, 1),
            (20, 1),
            (19, 1),
        ),
        (
            (0, 3),
            (1, 10),
            (11, 2),
            (12, 2),
            (74, 2),
            (106, 1),
            (85, 1),
            (75, 1),
            (70, 1),
        ),
        ((0, 3), (1, 10), (11, 2), (12, 2), (95, 2), (106, 2), (116, 1), (87, 1)),
        ((0, 3), (1, 10), (11, 2), (12, 2), (28, 2), (29, 2), (116, 2)),
        ((0, 1), (1, 1), (3, 3), (9, 10), (11, 3), (12, 2), (52, 1), (18, 1), (16, 1)),
        ((0, 1), (1, 3), (4, 10), (11, 3), (15, 2), (90, 2), (79, 1), (57, 1)),
        ((0, 3), (1, 10), (11, 3), (12, 3), (40, 2), (50, 2), (29, 1)),
        ((0, 3), (1, 10), (11, 3), (12, 3), (40, 3), (50, 1), (39, 1)),
        ((0, 3), (1, 10), (11, 3), (12, 3), (40, 3), (50, 2)),
        (
            (0, 4),
            (1, 10),
            (11, 2),
            (12, 1),
            (75, 1),
            (69, 1),
            (64, 1),
            (20, 1),
            (14, 1),
        ),
        ((0, 4), (1, 10), (11, 2), (13, 2), (68, 2), (65, 1), (74, 1), (21, 1)),
        ((0, 4), (1, 10), (11, 2), (15, 2), (67, 2), (73, 2), (55, 1)),
        ((0, 1), (1, 1), (3, 3), (9, 4), (11, 1), (12, 1), (14, 3), (20, 10)),
        ((0, 4), (1, 10), (11, 3), (12, 3), (68, 2), (76, 2)),
        ((0, 4), (1, 10), (11, 3), (12, 3), (50, 3), (40, 1)),
        ((0, 4), (1, 10), (11, 4), (12, 2), (76, 2), (79, 1), (57, 1)),
        ((0, 4), (1, 10), (11, 4), (12, 3), (68, 2), (76, 1)),
        ((0, 4), (1, 10), (11, 4), (15, 3), (59, 3)),
        ((0, 4), (1, 10), (11, 4), (12, 4), (28, 2)),
    ),
    2: (
        (
            (0, 10),
            (1, 10),
            (11, 2),
            (12, 1),
            (30, 1),
            (29, 1),
            (26, 1),
            (25, 1),
            (16, 1),
        ),
        ((0, 10), (1, 10), (11, 2), (14, 2), (24, 2), (25, 1), (21, 1), (15, 1)),
        ((0, 10), (1, 10), (11, 3), (12, 2), (76, 2), (69, 1), (68, 1)),
        ((0, 1), (1, 1), (3, 3), (9, 10), (11, 1), (12, 1), (14, 3), (20, 10)),
        ((0, 10), (1, 10), (11, 3), (12, 3), (68, 2), (76, 2)),
        ((0, 10), (1, 10), (11, 4), (13, 2), (35, 1), (21, 1), (14, 1)),
        ((0, 10), (1, 10), (11, 4), (13, 2), (24, 2), (21, 1)),
        ((0, 1), (1, 1), (3, 3), (9, 4), (11, 10), (12, 10)),
        ((0, 10), (1, 10), (11, 4), (37, 3), (38, 3)),
        ((0, 10), (1, 10), (11, 4), (12, 4), (28, 2)),
    ),
    3: (
        ((0, 10), (1, 10), (11, 10), (12, 1), (100, 1), (90, 1), (69, 1)),
        ((0, 10), (1, 10), (11, 10), (13, 2), (24, 2), (21, 1)),
        ((0, 1), (1, 1), (3, 3), (9, 10), (11, 10), (12, 10)),
        ((0, 10), (1, 10), (11, 10), (12, 3), (28, 2)),
        ((0, 10), (1, 10), (11, 10), (13, 4), (23, 1)),
    ),
    4: (((0, 10), (1, 10), (11, 10), (12, 10)),),
}


def sums_lower(p, t, k):
    if k == 0 or k == t:
        return 1
    return max(t - k + 1, k + 1, min(p, k * (t - k) + 1))


def singles(g, seq, rows, need, pool):
    """Finish with distinct singletons. An optional specified total also forbids complementary sums."""
    if need == 0:
        return seq
    p = g.p
    complement = sum(m for x, m in seq) + need - p
    heavy = tuple((x, m) for x, m in seq if 1 < m < p - 1)
    fixed_light = tuple((x, m) for x, m in seq if m < p - 1)
    pool &= ~rows[p - 1] & ~g.dilate(rows[2], (p - 1) // 2)
    for x, m in fixed_light:
        pool &= ~g.shift(rows[m], g.mul[m + 1][x])

    def vector_sum(x, y):
        return sum(
            stride * ((a + b) % p)
            for a, b, stride in zip(g.coords[x], g.coords[y], g.strides)
        )

    total = 0
    for x, m in seq:
        total = vector_sum(total, g.mul[m][x])
    support = sum(g.bit[x] for x, m in seq)

    def visit(s, d, mask, sites, half, value, target):
        if pop(mask) < d:
            return None
        if target is not None:
            if complement >= 0 and s[complement] & g.bit[g.mul[-1][target]]:
                return None
            if complement >= 1:
                mask &= ~g.shift(s[complement - 1], target)
            if pop(mask) < d:
                return None
            if d == 1:
                x = vector_sum(target, g.mul[-1][value])
                return (x,) if mask & g.bit[x] else None
        elif d == 1:
            return (next(bits(mask)),)
        if target is None and 0 <= complement < p:
            missing = g.full ^ s[complement]
            count = pop(missing)
            if not count:
                return None
            if count <= 18 and d >= 3:
                for t in bits(missing):
                    result = visit(s, d, mask, sites, half, value, g.mul[-1][t])
                    if result is not None:
                        return result
                return None
        # Every k-selection among the remaining d sites must miss -Sigma_(p-k).
        for k in range(2, min(d, p) + 1):
            if g.size - pop(s[p - k]) < sums_lower(p, d, k):
                return None
        pair = s[p - 2] | g.dilate(sites, 2)
        if target is not None and complement >= 2:
            pair |= g.shift(s[complement - 2], target)
        for a, m in heavy:
            pair |= g.shift(s[m - 1], g.mul[m + 1][a])
        order = []
        colors = []
        conflicts = {}
        remaining = mask
        color = 0
        while remaining:
            choices = remaining
            color += 1
            while choices:
                bit = choices & -choices
                x = bit.bit_length() - 1
                remaining ^= bit
                bad = (
                    g.shift(pair, g.mul[-1][x])
                    | g.shift(s[1], g.mul[2][x])
                    | g.shift(half, g.mul[(p + 1) // 2][x])
                )
                conflicts[x] = bad
                choices &= bad & ~bit
                order.append(x)
                colors.append(color)
        for x, c in zip(reversed(order), reversed(colors)):
            if c < d:
                break
            mask ^= g.bit[x]
            cand = mask & ~conflicts[x]
            if pop(cand) < d - 1:
                continue
            nxt = g.insert(s, x, 1)
            cand &= ~nxt[p - 1]
            for a, m in heavy:
                cand &= ~g.shift(nxt[m], g.mul[m + 1][a])
            if pop(cand) < d - 1:
                continue
            res = visit(
                nxt,
                d - 1,
                cand,
                sites | g.bit[x],
                half | g.bit[g.mul[(p + 1) // 2][x]],
                vector_sum(value, x),
                target,
            )
            if res is not None:
                return (x,) + res
        return None

    answer = visit(
        rows, need, pool, support, g.dilate(support, (p + 1) // 2), total, None
    )
    return None if answer is None else seq + tuple((x, 1) for x in answer)


def sorted_lights(hist):
    return [w for w, number in zip((4, 3, 2, 1), hist) for _ in range(number)]


def hist_of(seq):
    return tuple(sum(m == w for x, m in seq) for w in (4, 3, 2, 1))


def below(a, b):
    return all(sum(a[:j]) <= sum(b[:j]) for j in range(1, 5))


def children(h):
    for j in range(4):
        nxt = list(h)
        if j < 3:
            if not nxt[j + 1]:
                continue
            nxt[j + 1] -= 1
        nxt[j] += 1
        yield tuple(nxt)


def excluded_boundary(maxima):
    down = set()
    for h in maxima:
        stack = [h]
        while stack:
            v = stack.pop()
            if v in down:
                continue
            down.add(v)
            for j, w in enumerate(v):
                if w:
                    u = list(v)
                    u[j] -= 1
                    if j < 3:
                        u[j + 1] += 1
                    stack.append(tuple(u))
    outside = {n for v in down for n in children(v) if n not in down}
    return sorted(
        h for h in outside if not any(t != h and below(t, h) for t in outside)
    )


def typed_exists(g, ell, h, only_line=None, window=None):
    weights = [10] * ell + sorted_lights(h)
    if len(weights) < 2:
        return True

    def extend(seq, rows, left, pool):
        if not left:
            return True
        if left[0] == 1:
            return singles(g, seq, rows, len(left), pool) is not None
        w = left[0]
        fixed = tuple((x, m) for x, m in seq if m < 10)
        layers = g.layers(rows, fixed, (pool,) * min(4, w))
        candidates = layers[-1]
        if w == 10:
            for j in range(1, 11):
                candidates &= ~g.dilate(rows[11 - j], pow(j, -1, 11))
        count = left.count(w)
        if pop(candidates) < count:
            return False

        # Process equal-weight choices in increasing order, resetting this order at a new weight.
        def choose(sites, ss, allowed, eligible, quantity):
            if not quantity:
                return extend(sites, ss, left[count:], allowed)
            while pop(eligible) >= quantity:
                bit = eligible & -eligible
                eligible ^= bit
                x = bit.bit_length() - 1
                ns = g.insert(ss, x, w)
                new = sites + ((x, w),)
                en = eligible
                if quantity > 1:
                    f = tuple((u, m) for u, m in new if m < 10)
                    en = g.layers(ns, f, (en,) * min(4, w))[-1]
                    if w == 10:
                        for j in range(1, 11):
                            en &= ~g.dilate(ns[11 - j], pow(j, -1, 11))
                if choose(new, ns, allowed & ~bit, en, quantity - 1):
                    return True
            return False

        return choose(seq, rows, layers[0], candidates, count)

    for row in line_orbits() if only_line is None else (only_line,):
        ws = sorted((m for x, m in row), reverse=True)
        if ws[:2] != weights[:2]:
            continue
        if weights[1] == 1 and len(weights) - 1 > (g.p + 1) * (len(row) - 1):
            continue
        remaining = weights.copy()
        for w in ws:
            if w not in remaining:
                break
            remaining.remove(w)
        else:
            if not remaining:
                return True
            seed = row + ((11, remaining[0]),)
            rows = g.sequence(seed)
            if rows is None:
                continue
            free = g.full & ~2047 & ~g.bit[11]
            rest = remaining[1:]
            if window is None or not rest:
                if extend(seed, rows, rest, free):
                    return True
            else:
                # Choose a site of the largest remaining weight. The windows cover all sites.
                w = rest[0]
                fixed = tuple((x, m) for x, m in seed if m < 10)
                opt = g.layers(rows, fixed, (free,) * w)[-1]
                for x in bits(opt & window):
                    restricted = free & ~g.bit[x]
                    if w == 1:
                        restricted &= ~((g.bit[x] << 1) - 1)
                    if extend(
                        seed + ((x, w),), g.insert(rows, x, w), rest[1:], restricted
                    ):
                        return True
    return False


@lru_cache(None)
def cosine(p):
    out = []
    for k in range(p):
        t = Fraction(666 * min(k, p - k), 106 * p)
        a = sum(Fraction((-1) ** j * t ** (2 * j), factorial(2 * j)) for j in range(7))
        out.append(-((-a.numerator * 10**6) // a.denominator))
    return out


def rootupper(n, d):
    t = isqrt(n // d)
    return t + (t * t * d < n)


def cycles(n, i=1):
    if n == 0:
        return (((), 1),)
    out = []
    for j in range(i, n + 1):
        for ks, _ in cycles(n - j, j):
            a = (j,) + ks
            den = prod(k ** a.count(k) * factorial(a.count(k)) for k in set(a))
            out.append((a, factorial(n) // den))
    return tuple(out)


def profiles(p, n, cap):
    # Find projected profiles for a critical pencil of a squarefree support.
    if n < p:
        return []
    B = comb(n, p)
    finger = 1 << (n + 3)
    w = n + 3
    mask = (1 << (p * w)) - 1
    digit = finger - 1

    def rot(v, r):
        k = (r % p) * w
        return ((v << k) & mask) | (v >> (p * w - k))

    def entries(start, end, amax):
        def rec(i, seg, rows):
            if i == end:
                word = sum(
                    (rot(v, -1) if start else v) << (p * w * j)
                    for j, v in enumerate(rows)
                )
                yield sum(seg), seg, word
                return
            for b in range(amax + 1):
                if sum(seg) + b > n:
                    break
                if b == 0:
                    nr = rows
                else:
                    nr = (rows[0],) + tuple(
                        rows[j] + rot(rows[j - 1], i) for j in range(1, p + 1)
                    )
                    rows = nr
                yield from rec(i + 1, seg + (b,), nr)

        return rec(start, (), (1,) + (0,) * p)

    split = p // 2
    groups = {}
    for _, s, wrd in entries(split, p, cap):
        groups.setdefault(sum(s), []).append((s, max(s), wrd))
    K = p + 1
    shift = (p * p + p - 1) * w
    cut = B // K
    ans = []
    for total, s, left in entries(0, split, cap):
        a, b = s[:2]
        if not a >= b >= max(s[2:]) or not b:
            continue
        for suf, c, right in groups.get(n - total, ()):
            if c > b or (left * right >> shift) & digit > cut:
                continue
            q = s + suf
            if any(
                tuple(q[(u + (v - u) * i) % p] for i in range(p)) > q
                for u in range(p)
                if q[u] == a
                for v in range(p)
                if v != u and q[v] == b
            ):
                continue
            ans.append(q)
    return ans


def apfree(xs, p):
    return all((2 * x - y) % p not in xs for x in xs for y in xs if x != y)


def spread_filter(p, q, spread):
    total = sum(q)
    k = min(p, total - p)
    goal = 0 if k == p else sum(i * v for i, v in enumerate(q)) % p
    dp = [[0] * p for _ in range(k + 1)]
    dp[0][0] = 1
    for i, v in enumerate(q):
        if not v:
            continue
        for sz in range(k, 0, -1):
            for j in range(1, min(v, sz) + 1):
                s = spread[v][j]
                for r, val in enumerate(dp[sz - j]):
                    dp[sz][(r + i * j) % p] |= val << s
    return dp[k][goal] < (1 << (p - 1))


def prep(p, n):
    opts = [[()]]
    for k in range(1, p + 1):
        a = [xs for xs in combinations(range(p), k) if apfree(xs, p)]
        if not a:
            break
        opts.append(a)
    spr = [
        tuple(
            min(len({sum(u) % p for u in combinations(xs, j)}) - 1 for xs in o)
            for j in range(len(o[0]) + 1)
        )
        for o in opts
    ]
    a = profiles(p, n, len(opts) - 1)
    return [q for q in a if spread_filter(p, q, spr)], opts


def squarefree(p, n):
    g = Space(p, 2)
    qs, opts = prep(p, n)

    trans = [
        [
            pat
            for pat in group
            if pat == min(tuple(sorted((x + a) % p for x in pat)) for a in range(p))
        ]
        for group in opts
    ]
    first = [
        [
            pat
            for pat in group
            if pat
            == min(
                tuple(sorted((x * a + b) % p for x in pat))
                for a in range(1, p)
                for b in range(p)
            )
        ]
        for group in trans
    ]
    pats = [[(sum(1 << x for x in group), group) for group in level] for level in opts]

    @lru_cache(20000)
    def fits(k, m):
        return [v for v, grp in pats[k] if v & m == v]

    triples = [[0] * g.size for _ in g.coords]
    for x in range(g.size):
        for y in range(x):
            triples[x][y] = triples[y][x] = sum(
                1
                << sum(
                    ((a + t * (b - a)) % p) * s
                    for a, b, s in zip(g.coords[x], g.coords[y], g.strides)
                )
                for t in (2, (p + 1) // 2, -1)
            )

    def add(st, domain, rows, ss):
        for x in ss:
            if not (g.bit[x] & domain & ~rows[-1]):
                return None
            for a in st:
                domain &= ~triples[a][x]
            rows = g.insert(rows, x, 1)
            st = st + (x,)
        return st, domain, rows

    def lift(st, domain, rows, remaining):
        if not remaining:
            return st
        domain &= ~rows[-1]
        options = [
            (fits(k, (domain >> (p * y)) & ((1 << p) - 1)), y) for k, y in remaining
        ]
        choices, y = min(options, key=lambda val: len(val[0]))
        later = [v for v in remaining if v[1] != y]
        for c in choices:
            nxt = add(st, domain, rows, [p * y + x for x in bits(c)])
            if nxt:
                res = lift(*nxt, later)
                if res:
                    return res
        return None

    for index, q in enumerate(qs):
        rem = tuple((k, y) for y, k in enumerate(q) if k and y > 1)
        for a in first[q[0]]:
            for b in trans[q[1]]:
                seed = add((), g.full, g.zero, a + tuple(p + x for x in b))
                if seed:
                    ans = lift(*seed, rem)
                    if ans:
                        return ans
    return None


FRAME_ORDERS = tuple(permutations(range(4)))


def determinant(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def normalizations(g, sites):
    """Sorted extras when each ordered affine frame is sent to 0,e1,e2,e3."""
    p = g.p
    pts = [g.coords[x] for x in sites]
    for ids in combinations(range(len(pts)), 4):
        origin = pts[ids[0]]
        dif = [tuple(x - y for x, y in zip(pt, origin)) for pt in pts]
        u, v, w = (dif[i] for i in ids[1:])
        det = determinant(u, v, w) % p
        if not det:
            continue
        inv = pow(det, -1, p)
        extra = []
        for j, d in enumerate(dif):
            if j in ids:
                continue
            a = determinant(d, v, w) * inv % p
            b = determinant(u, d, w) * inv % p
            c = determinant(u, v, d) * inv % p
            extra.append(((1 - a - b - c) % p, a, b, c))
        for _, i, j, k in FRAME_ORDERS:
            yield tuple(sorted(t[i] + p * t[j] + p * p * t[k] for t in extra))


def planes(g):
    p = g.p
    result = []
    for u in (
        [(1, y, z) for y in range(p) for z in range(p)]
        + [(0, 1, z) for z in range(p)]
        + [(0, 0, 1)]
    ):
        rows = [0] * p
        for i, a in enumerate(g.coords):
            rows[sum(x * y for x, y in zip(u, a)) % p] |= 1 << i
        result += rows
    return result


def orbits(g, a, mask):
    maps = []
    for images in permutations(a, 4):
        orig = g.coords[images[0]]
        cols = [tuple(t - s for t, s in zip(g.coords[i], orig)) for i in images[1:]]
        if determinant(*cols) % g.p == 0:
            continue

        def mapped(x, o=orig, cl=cols):
            v = g.coords[x]
            return sum(
                g.strides[j] * ((e + sum(v[k] * cl[k][j] for k in range(3))) % g.p)
                for j, e in enumerate(o)
            )

        if all(mapped(x) in a for x in a):
            maps.append(mapped)
    result = []
    while mask:
        x = (mask & -mask).bit_length() - 1
        orb = sum(g.bit[t] for t in {f(x) for f in maps})
        result.append((x, orb))
        mask &= ~orb
    return result


def choose_cuts(ls, fixed, pc, need, g):
    ranked = []
    cover = ls[0]
    for mask, c in pc:
        c -= sum(w for x, w in fixed if mask & g.bit[x])
        if c < 0:
            return [(mask, -1)]
        if c < need and mask & cover:
            used = sum(pop(row & mask) for row in ls)
            if used > c:
                ranked.append((mask, c, used))
    total = sum(pop(r) for r in ls)
    best = sorted(ranked, key=lambda u: (total - u[2]) * 100 // (need - u[1]))[:16]
    props = [(m, c) for m, c, _ in best]
    for j, (m, c, _) in enumerate(best):
        for mm, cc, _ in best[j + 1 :]:
            if cc + c < need:
                props.append((m | mm, c + cc))
    for fac in (1, 3):
        part = 0
        cost = 0
        curr = ls
        for k in range(5):
            opts = [
                (sum(pop(r & m) for r in curr), c, m)
                for m, c, _ in ranked
                if c + cost < need
            ]
            if not opts:
                break
            u, c, m = max(opts, key=lambda y: y[0] * 100 // (y[1] + fac))
            if u <= c:
                break
            cost += c
            part |= m
            props.append((part, cost))
            curr = [r & ~m for r in curr]
    return sorted(
        set(props), key=lambda u: sum(pop(r & ~u[0]) for r in ls) * 100 // (need - u[1])
    )[:10]


def uniform_extension(g, seq, need, w, allowed=None):
    s = g.sequence(seq)
    pp = g.p
    if s is None:
        return False
    base = g.full & ~sum(g.bit[a] for a, m in seq)

    def cand(rows, cs, pool):
        return g.layers(rows, tuple((x, m) for x, m in cs if m < g.p - 1), (pool,) * w)[
            -1
        ]

    if allowed is not None:
        base &= allowed
    root = cand(s, seq, base)
    neighbors = {}
    for x in bits(root):
        neighbors[x] = cand(g.insert(s, x, w), seq + ((x, w),), root ^ g.bit[x])

    def visit(rows, cs, mask, d):
        if d == 0:
            return cs
        if pop(mask) < d:
            return None
        mask = cand(rows, cs, mask) if len(cs) > len(seq) + 1 else mask
        if pop(mask) < d:
            return None
        if d == 1:
            return cs + ((next(bits(mask)), w),)
        # pair refinement with higher-demand interactions at the current partial set
        coef = [(i, j) for i in range(1, w + 1) for j in range(1, w + 1)]
        inv = {j: pow(j, -1, pp) for j in range(1, w + 1)}
        bad = {}
        for v in range(2, 2 * w + 1):
            a = rows[pp - v]
            for o, m in cs:
                if m < pp - 1 and v <= m + 1:
                    a |= g.shift(rows[m + 1 - v], g.mul[m + 1][o])
            bad[v] = a
        tables = (
            [(g.dilate(bad[i + j], inv[j]), g.mul[(-i * inv[j]) % pp]) for i, j in coef]
            if len(cs) > len(seq)
            else []
        )
        un = mask
        order = []
        color = 0
        conf = {}
        while un:
            ch = un
            color += 1
            while ch:
                b = ch & -ch
                x = b.bit_length() - 1
                un ^= b
                c = ~neighbors[x]
                if len(cs) > len(seq) and ch ^ b:
                    for row, sc in tables:
                        c |= g.shift(row, sc[x])
                conf[x] = c
                ch &= c & ~b
                order.append((x, color))
        for x, c in reversed(order):
            if c < d:
                break
            mask ^= g.bit[x]
            res = visit(g.insert(rows, x, w), cs + ((x, w),), mask & ~conf[x], d - 1)
            if res:
                return res
        return None

    return visit(s, seq, root, need) is not None


@lru_cache(None)
def space(p, d):
    return Space(p, d)


@lru_cache(None)
def spatial_planes(p):
    return planes(space(p, 3))


def spanning_five(g, w):
    frame = (0,) + g.strides
    seq = tuple((x, w) for x in frame)
    rows = g.sequence(seq)
    limit = g.full & ~sum(g.bit[x] for x in frame)
    if w < g.p - 1:
        options = g.layers(rows, seq, (limit,) * w)[-1]
    else:
        options = limit
        for j in range(1, g.p):
            options &= ~g.dilate(rows[g.p - j], pow(j, -1, g.p))
    by = {}
    for x in bits(options):
        v = g.coords[x]
        rel = (sum(v) - 1, *(-a for a in v), 1)
        key = min(tuple(sorted(i * a % g.p for a in rel)) for i in range(1, g.p))
        by.setdefault(key, frame + (x,))
    return tuple(by.values())


@lru_cache(None)
def cycle_cost(p, M, D):
    scale = 128

    @lru_cache(None)
    def product_bound(exponents):
        power = sum(exponents)
        if not power:
            return 1
        budget = D
        z = Fraction(1)
        for i, v in enumerate(exponents):
            if budget * v >= power * M * M:
                z *= M ** (2 * v)
                budget -= M * M
                power -= v
            else:
                for a in exponents[i:]:
                    z *= Fraction(budget * a, power) ** a
                break
        return Fraction(rootupper(z.numerator * scale**2, z.denominator), scale)

    cost = 0
    for lengths, mult in cycles(p):
        if len(lengths) == 1:
            continue
        counts = Counter(min(k, p - k) for k in lengths)
        bounds = []
        for i, j in combinations(range(len(lengths)), 2):
            a = counts.copy()
            a[min(lengths[i], p - lengths[i])] -= 1
            a[min(lengths[j], p - lengths[j])] -= 1
            exp = tuple(sorted((v for v in a.values() if v), reverse=True))
            bounds.append(product_bound(exp))
        cost += mult * min(bounds)
    return cost


def five_four_plane():
    g = space(11, 2)
    base = ((0, 4), (1, 4), (11, 4))
    rs = g.sequence(base)
    avail = g.full & ~sum(g.bit[x] for x, m in base)
    sites = g.layers(rs, base, (avail,) * 4)[-1]
    total = 0
    for x, y in combinations(bits(sites), 2):
        rows = g.sequence(base + ((x, 4), (y, 4)))
        if rows is not None:
            total += 1
            check(pop(rows[8]) == 121 and pop(rows[9]) == 120, "five-pile sums")
    check(total == 6, "rooted planar extensions")
    triples = [
        s for s in combinations_with_replacement(range(1, 11), 3) if sum(s) % 11 == 0
    ]

    def height(row):
        j = len(row)
        if j == 11:
            return sum(
                v if v < 3 else 4 if row[11 - i] else 20 for i, v in enumerate(row) if i
            )
        best = 0
        for v in range(4):
            r = row + (v,)
            if any(t[-1] == j and all(r[i] >= t.count(i) for i in t) for t in triples):
                continue
            best = max(best, height(r))
        return best

    check(height((0,)) == 61, "outside slice budget")


def rank(points, d, p):
    powers = [
        (a, b, c)
        for a in range(d + 1)
        for b in range(d + 1 - a)
        for c in range(d + 1 - a - b)
    ]
    pivots = {}
    for x, y, z in sorted(points):
        row = [(pow(x, a, p) * pow(y, b, p) * pow(z, c, p)) % p for a, b, c in powers]
        for j, v in enumerate(row):
            if not v:
                continue
            if j in pivots:
                ref = pivots[j]
                for l in range(j, len(row)):
                    row[l] = (row[l] - v * ref[l]) % p
            else:
                iv = pow(v, -1, p)
                pivots[j] = [u * iv % p for u in row]
                break
    return len(pivots)


def lower_witness(p):
    g = space(p, 3)
    coords = (
        (0, 0, 0),
        (2, 0, 0),
        (0, 2, 0),
        (1, 0, 1),
        (1, 0, -1),
        (0, 1, 1),
        (0, 1, -1),
        (1, 1, 1),
        (1, 1, -1),
    )
    seq = tuple((sum((a % p) * s for a, s in zip(v, g.strides)), p - 1) for v in coords)
    check(g.sequence(seq) is not None, "lower EGZ witness")
    r = g.sequence(seq[1:])
    check(r is not None and all(not (a & 1) for a in r[1:]), "short lower witness")


def check_planar_witnesses():
    g = space(11, 2)
    caps = []
    for ell, wits in sorted(PLANAR_WITNESSES.items()):
        maxima = [hist_of(v) for v in wits]
        for h, seq in zip(maxima, wits):
            check(
                sum(m == 10 for x, m in seq) == ell and g.sequence(seq) is not None,
                "planar witness",
            )
            check(sum(below(h, t) for t in maxima) == 1, "non-maximal frontier entry")
        caps.append(
            tuple(
                10 * ell
                + max(
                    sum(min(w, k) * c for w, c in zip((4, 3, 2, 1), h)) for h in maxima
                )
                for k in range(1, 5)
            )
        )
    check(
        caps
        == [
            (16, 16, 18, 20),
            (20, 22, 24, 24),
            (27, 29, 30, 30),
            (34, 35, 35, 35),
            (40, 40, 40, 40),
        ],
        "typed capacities",
    )
    check(
        [h for h in map(hist_of, PLANAR_WITNESSES[0]) if sum(sorted_lights(h)) == 20]
        == [(5, 0, 0, 0)],
        "mass twenty profile",
    )


class SubdivideSearch(Exception):
    """The caller restarts the complete search partitioned by heaviest site."""


def next_orbits(g, parents):
    frame = (0,) + g.strides
    pending = set()
    for parent in parents:
        neg = g.seed(parent)
        for x in bits(g.full & ~neg[-1]):
            if g.capacity(neg, x, (g.p - 1)) == (g.p - 1):
                pending.add(tuple(sorted((*parent[4:], x))))
    level = []
    while pending:
        sites = frame + pending.pop()
        level.append(sites)
        pending.difference_update(normalizations(g, sites))
    return level


class Planes:
    def __init__(self, g):
        p = g.p
        if len(g.strides) == 2:
            normals = [(1, z) for z in range(p)] + [(0, 1)]
        else:
            normals = [(1, y, z) for y in range(p) for z in range(p)]
            normals += [(0, 1, z) for z in range(p)] + [(0, 0, 1)]
        self.slices = []
        self.values = []
        for normal in normals:
            values = bytes(sum(a * x for a, x in zip(normal, v)) % p for v in g.coords)
            masks = [0] * p
            for i, z in enumerate(values):
                masks[z] |= 1 << i
            self.values.append(values)
            self.slices.append(masks)

    @lru_cache(maxsize=4)
    def initial_cuts(self, anchors, need, q, flat_caps):
        cuts = []
        for values, masks in zip(self.values, self.slices):
            counts = [0] * len(masks)
            for x in anchors:
                counts[values[x]] += 1
            for count, mask in zip(counts, masks):
                demand = need + count * q - flat_caps[count]
                if demand > 0:
                    cuts.append((mask, demand))
        return cuts


def bounded_extension(
    g,
    planes,
    anchors,
    light_limit,
    node_budget=None,
    strong=False,
    target=None,
    flat_caps=None,
    fixed=(),
):
    """Exact branch and bound for a prescribed total length."""
    start = g.seed(anchors)
    target = 9 * (g.p - 1) + 1 if target is None else target
    flat_caps = [4 * (g.p - 1)] * 5 if flat_caps is None else flat_caps
    need = target - len(anchors) * (g.p - 1) - sum(m for x, m in fixed)
    centers = {}
    for a, m in fixed:
        without = start
        for _ in range(m):
            check(g.capacity(start, a, 1) == 1, "illegal fixed occurrence")
            start = g.add_one(start, a)
            centers = {x: (w, g.add_one(n, a)) for x, (w, n) in centers.items()}
        centers[a] = (m, without)
    pool = g.full & ~start[-1]
    for x, m in fixed:
        pool &= ~(1 << x)
    single_lights = strong and light_limit == 1
    if single_lights:
        partial_support = (*anchors, *(x for x, m in fixed))
        for i, a in enumerate(partial_support):
            for b in partial_support[i + 1 :]:
                av, bv = g.coords[a], g.coords[b]
                for t in (2, -1, (g.p + 1) // 2):
                    x = sum(
                        s * ((x0 + t * (x1 - x0)) % g.p)
                        for s, x0, x1 in zip(g.strides, av, bv)
                    )
                    pool &= ~(1 << x)
    # Planes with positive initial outside demand suffice. That demand can
    # only decrease when new terms are added.
    constraints = planes.initial_cuts(
        anchors, target - len(anchors) * (g.p - 1), (g.p - 1), tuple(flat_caps)
    )
    for x, m in fixed:
        bit = 1 << x
        constraints = [
            (mask, d if mask & bit else d - m)
            for mask, d in constraints
            if mask & bit or d > m
        ]
    constraints = list(constraints)
    if strong and len(g.strides) == 3:
        single_flats = [
            (mask, need - d)
            for mask, d in constraints
            if (mask & pool) and need - d < need
        ]
        joint = {}
        for j, (first, first_cap) in enumerate(single_flats):
            for second, second_cap in single_flats[j + 1 :]:
                d = need - first_cap - second_cap
                if d > 0:
                    mask = first | second
                    joint[mask] = max(d, joint.get(mask, 0))
        best_joint = sorted(
            joint.items(), key=lambda item: pop(pool & ~item[0]) * light_limit - item[1]
        )
        constraints.extend(best_joint[:12])
    nodes = 0
    caps = [light_limit] * g.size

    def visit(neg, allowed, remaining, cuts, centers):
        nonlocal nodes
        nodes += 1
        if node_budget is not None and nodes > node_budget:
            raise SubdivideSearch
        allowed &= ~neg[-1]
        small_caps = {}
        for mask, demand in cuts:
            inside = remaining - demand
            if inside < 0:
                return False
            if inside == 0:
                allowed &= ~mask
            elif inside < light_limit:
                small_caps[inside] = small_caps.get(inside, 0) | mask
        if remaining == 0:
            return True
        if not single_lights:
            for a, (m, minus_a) in centers.items():
                forbidden = 0
                for j in range(2, m + 2):
                    forbidden |= g.shift(minus_a[j - 1], g.mul[j][a])
                allowed &= ~(forbidden & ~(1 << a))
        if single_lights:
            layers = [allowed]
            bounds = None
        else:
            layers = [0] * light_limit
            bounds = {}
            for x in bits(allowed):
                bit = 1 << x
                site_cap = caps[x]
                for cut_cap, mask in small_caps.items():
                    if mask & bit and cut_cap < site_cap:
                        site_cap = cut_cap
                cap = g.capacity(neg, x, site_cap)
                if strong and cap:
                    m, minus_x = centers.get(x, (0, neg))
                    for j in range(2, m + cap + 2):
                        if (minus_x[j] >> g.mul[-j][x]) & 1:
                            cap = max(0, j - m - 2)
                            break
                if cap:
                    bounds[x] = cap
                    for j in range(cap):
                        layers[j] |= bit
        allowed = layers[0]
        options = []
        for mask, demand in [(0, remaining), *cuts]:
            outside = allowed & ~mask
            total = sum(pop(row & outside) for row in layers)
            if total < demand:
                return False
            options.append((total - demand, pop(outside), -demand, outside))
        options.sort()
        incompatible = {}
        if strong:
            current_sites = (*anchors, *centers)
            half_sites = sum(1 << g.mul[(g.p + 1) // 2][a] for a in current_sites)
            double_sites = sum(1 << g.mul[2][a] for a in current_sites)

        def colored_bound(mask):
            # A color consists of sites which cannot coexist, so only the
            # largest site capacity in that color can be used.
            weight = 0
            while mask:
                candidates = mask
                first = True
                for layer in reversed(layers):
                    choices = candidates & layer
                    while choices:
                        bit = choices & -choices
                        x = bit.bit_length() - 1
                        if first:
                            weight += 1 if single_lights else bounds[x]
                            first = False
                        mask ^= bit
                        if x not in incompatible:
                            incompatible[x] = g.shift(neg[-2], g.mul[-1][x])
                            if strong:
                                incompatible[x] |= g.shift(neg[1], g.mul[2][x])
                                incompatible[x] |= g.shift(
                                    half_sites, g.mul[(g.p + 1) // 2][x]
                                )
                                incompatible[x] |= g.shift(double_sites, g.mul[-1][x])
                        candidates &= incompatible[x] & ~bit
                        choices = candidates & layer
            return weight

        choice = None
        best_score = None
        for _, size, minus_d, outside in options[:4]:
            if not size:
                return False
            excess = colored_bound(outside) + minus_d
            if excess < 0:
                return False
            score = (excess, size)
            if best_score is None or score < best_score:
                best_score = score
                choice = (outside, -minus_d)
        outside, demand = choice
        if single_lights:
            ordered = list(bits(outside))
            total = len(ordered)
        else:
            ordered = sorted(bits(outside), key=lambda x: -bounds[x])
            total = sum(bounds[x] for x in ordered)
        for x in ordered:
            bit = 1 << x
            caps[x] -= 1
            nxt = g.add_one(neg, x)
            next_cuts = [
                (mask, d) if mask & bit else (mask, d - 1)
                for mask, d in cuts
                if (mask & bit or d > 1)
            ]
            new_centers = {}
            next_allowed = allowed if caps[x] else allowed ^ bit
            if single_lights:
                new_centers = dict(centers)
                new_centers[x] = (1, None)
                next_allowed &= ~g.shift(neg[1], g.mul[2][x])
                next_allowed &= ~g.shift(half_sites, g.mul[(g.p + 1) // 2][x])
                next_allowed &= ~g.shift(double_sites, g.mul[-1][x])
            elif strong:
                for a, (m, minus_a) in centers.items():
                    if a != x:
                        new_centers[a] = (m, g.add_one(minus_a, x))
                m, minus_x = centers.get(x, (0, neg))
                new_centers[x] = (m + 1, minus_x)
            if visit(nxt, next_allowed, remaining - 1, next_cuts, new_centers):
                return True
            caps[x] += 1
            allowed ^= bit
            total -= 1 if single_lights else bounds[x]
            if total < demand:
                break
        return False

    return visit(start, pool, need, constraints, centers), nodes


def baseline_cuts(layers, fixed, need, plane_bounds):
    # Any subset of these valid plane bounds can be used. The ordering only
    # affects traversal. Concentrated portions of the candidate set are tried first.
    ranked = []
    for plane, base_cap in plane_bounds:
        cap = base_cap - sum(m for x, m in fixed if plane & (1 << x))
        if cap < 0:
            return ((plane, cap),)
        if cap >= need:
            continue
        size = sum(pop(row & plane) for row in layers)
        if size:
            ranked.append((plane, cap, size))
    ranked.sort(key=lambda item: -(item[2] * 1000 // (item[1] + 2)))
    cuts = [(m, c) for m, c, size in ranked[:12]]
    for i, (first, c1, _) in enumerate(ranked[:20]):
        for second, c2, _ in ranked[i + 1 : 24]:
            if c1 + c2 < need:
                cuts.append((first | second, c1 + c2))
    cuts.sort(
        key=lambda pair: (
            sum(pop(row & ~pair[0]) for row in layers) * 1000 // (need - pair[1])
        )
    )
    return cuts[:12]


def replay_five_11(x):
    g = space(11, 3)
    frame = (0, 1, 11, 121)
    A = frame + (x,)
    occ = sum(g.bit[t] for t in A)
    caps = (20, 24, 30, 35, 40)
    flats = spatial_planes(11)
    if x in FIVE_CUTS:
        force, hints = FIVE_CUTS[x]
        cuts = []
        for indices in hints:
            part = cost = 0
            for i in indices:
                flat = flats[i]
                l = pop(flat & occ)
                part |= flat
                cost += caps[l] - 10 * l
            check(0 <= cost < 41, "five-anchor flat union")
            cuts.append((part, cost))
        check(
            not light_search(g, A, (), 4, 41, cuts=cuts, first_cut=force),
            "five-anchor extension",
        )
        return
    rows = g.seed(A)
    root = g.layers(rows, (), (g.full & ~occ,) * 4)
    orb = dict(orbits(g, A, root[0]))
    maps = {t: mask for mask in orb.values() for t in bits(mask)}
    bounds = [(f, caps[pop(occ & f)] - 10 * pop(occ & f)) for f in flats]
    excluded = 0
    for x in ORBIT_FILTERS[A[-1]]:
        mask = maps[x]
        check(not (mask & excluded), "overlapping peeled orbit")
        for w in range(1, 5):
            if not g.bit[x] & root[w - 1]:
                break
            fix = ((x, w),)
            ls = g.layers(
                g.insert(rows, x, w),
                fix,
                tuple(r & ~(excluded | g.bit[x]) for r in root),
            )
            cuts = baseline_cuts(ls, fix, 41 - w, bounds)
            check(
                not light_search(g, A, fix, 4, 41 - w, excluded, cuts),
                "five-anchor orbit extension",
            )
        excluded |= mask
    if sum(pop(layer & ~excluded) for layer in root) >= 41:
        ls = tuple(r & ~excluded for r in root)
        cuts = baseline_cuts(ls, (), 41, bounds)
        check(
            not light_search(g, A, (), 4, 41, excluded, cuts),
            "residual five-anchor extension",
        )


@lru_cache(None)
def projection_bounds(p):
    return Planes(space(p, 3))


def replay_six_11(A):
    p = 11
    g = space(p, 3)
    ps = projection_bounds(p)
    caps = (20, 24, 30, 35, 40)
    try:
        found, _ = bounded_extension(g, ps, A, 4, 2600, strong=True, flat_caps=caps)
        check(not found, "six-anchor extension")
        return
    except SubdivideSearch:
        pass
    rows = g.seed(A)
    for w in range(1, 5):
        if w == 1:
            local = tuple(min(v, 16 + 9 * i) for i, v in enumerate(caps))
            check(
                not bounded_extension(g, ps, A, 1, strong=True, flat_caps=local)[0],
                "six singleton",
            )
            continue
        allowed = g.layers(rows, (), (g.full,) * w)[-1]
        for x, _ in orbits(g, A, allowed):
            check(
                not bounded_extension(
                    g, ps, A, w, strong=True, fixed=((x, w),), flat_caps=caps
                )[0],
                "heaviest marked pile at six anchors",
            )


FIVE_CUTS = {
    133: (
        True,
        (
            (1, 1332),
            (0, 1331, 1452),
            (0, 1, 1331),
            (0, 1331, 1332),
            (0, 133, 1331),
            (1, 1331),
            (0, 1330, 1331),
            (0, 1331),
            (0, 1332),
            (1, 1453),
            (0, 133, 1452),
            (133, 1331, 1452),
            (0, 1, 1452),
            (1331, 1332, 1452),
        ),
    ),
    134: (
        False,
        (
            (1332, 1453),
            (1332,),
            (1453,),
            (1331, 1332),
            (1452, 1453),
            (1331,),
            (1452,),
            (1332, 1452),
            (1331, 1453),
            (1331, 1452),
            (133,),
            (0,),
        ),
    ),
    135: (
        False,
        (
            (1332, 1453),
            (1332,),
            (1453,),
            (1331, 1332),
            (1452, 1453),
            (1332, 1452),
            (1331, 1453),
            (1331,),
            (1452,),
            (1331, 1452),
            (0,),
            (0, 1332),
        ),
    ),
    136: (
        False,
        (
            (1332, 1453),
            (1332,),
            (1453,),
            (1331, 1332),
            (1452, 1453),
            (1332, 1452),
            (1331, 1453),
            (1331,),
            (1452,),
            (133, 1332),
            (133, 1453),
            (1331, 1452),
        ),
    ),
    137: (
        True,
        (
            (1331, 1332, 1453),
            (1332, 1453),
            (1332, 1452, 1453),
            (1331, 1332, 1452),
            (188, 1332, 1452),
            (1332, 1452),
            (1331, 1452, 1453),
            (66, 1332, 1452),
            (0, 1331, 1452),
            (66, 1331, 1332),
            (738, 1331, 1453),
            (1331, 1453),
            (188, 1332),
            (738, 1331, 1452),
        ),
    ),
    145: (
        False,
        (
            (1452, 1453),
            (1453,),
            (0, 1453),
            (1331, 1453),
            (1452,),
            (210, 1453),
            (133, 1453),
            (0,),
            (1331,),
            (0, 1452),
            (1331, 1452),
            (210, 1452),
        ),
    ),
    146: (
        False,
        (
            (1452, 1453),
            (1453,),
            (484, 1453),
            (133, 1453),
            (1331, 1453),
            (0, 1453),
            (1452,),
            (133, 1452),
            (133,),
            (1331, 1452),
            (1331,),
            (0, 1452),
        ),
    ),
    147: (
        False,
        (
            (1452, 1453),
            (1453,),
            (0, 1453),
            (188, 1453),
            (1331, 1453),
            (1452,),
            (0, 1452),
            (0,),
            (188, 1452),
            (188,),
            (1331, 1452),
            (1331,),
        ),
    ),
    157: (
        False,
        (
            (1452, 1453),
            (1453,),
            (1222, 1453),
            (1330, 1453),
            (188, 1453),
            (0, 1453),
            (1331, 1453),
            (1452,),
            (88, 1453),
            (1419, 1453),
            (188, 1452),
            (188,),
        ),
    ),
    158: (
        False,
        (
            (1452, 1453),
            (1453,),
            (1331, 1453),
            (1452,),
            (0, 1453),
            (133, 1453),
            (1331,),
            (1331, 1452),
            (0, 1452),
            (133, 1452),
            (0, 1331),
            (133, 1331),
        ),
    ),
    267: (
        False,
        (
            (1330,),
            (1331,),
            (1452,),
            (0,),
            (1330, 1331),
            (1330, 1452),
            (1331, 1452),
            (0, 1330),
            (44, 1330),
            (484, 1330),
            (0, 1331),
            (0, 1452),
        ),
    ),
    315: (
        False,
        (
            (22,),
            (738,),
            (1330,),
            (1331,),
            (1452,),
            (22, 1330),
            (22, 1452),
            (738, 1330),
            (738, 1331),
            (1331, 1452),
            (22, 738),
            (22, 1331),
        ),
    ),
}


ORBIT_FILTERS = {
    12: (
        619,
        629,
        727,
        728,
        729,
        738,
        739,
        740,
        744,
        745,
        750,
        751,
        755,
        756,
        762,
        766,
        767,
        606,
        607,
        608,
        617,
        618,
        624,
        625,
        630,
        635,
        636,
        641,
        646,
        647,
        848,
        849,
        859,
        860,
        864,
        865,
        866,
        871,
        875,
        876,
        877,
        485,
        486,
        487,
        488,
        496,
        497,
        498,
        499,
        504,
        508,
        509,
        510,
        515,
        520,
        521,
        526,
        532,
        537,
        969,
        970,
        980,
        981,
        984,
        985,
        986,
        992,
        995,
        996,
        997,
        375,
        376,
        377,
        378,
        384,
        387,
        388,
        389,
        395,
        399,
        400,
        406,
        411,
        417,
        1090,
        1101,
        1104,
        1105,
        1106,
        1107,
        1211,
        1222,
        1224,
        1225,
        1226,
        1227,
        243,
        244,
        245,
        246,
        247,
        254,
        255,
        256,
        257,
        258,
        266,
        267,
        268,
        269,
        278,
        279,
        280,
        290,
        291,
        302,
        122,
        123,
        124,
        125,
        126,
        133,
        134,
        135,
        136,
        137,
        145,
        146,
        147,
        148,
        157,
        158,
        159,
        169,
        170,
        181,
        364,
        365,
        366,
        367,
    ),
    13: (
        616,
        617,
        618,
        619,
        620,
        625,
        627,
        628,
        629,
        630,
        631,
        662,
        663,
        664,
        665,
        666,
        677,
        727,
        728,
        729,
        737,
        738,
        739,
        740,
        745,
        746,
        748,
        749,
        750,
        751,
        752,
        757,
        759,
        760,
        761,
        762,
        763,
        769,
        770,
        771,
        772,
        773,
        774,
        775,
        781,
        782,
        783,
        784,
        785,
        786,
        794,
        796,
        798,
        804,
        815,
        826,
        827,
        837,
        838,
        606,
        607,
        608,
        637,
        638,
        639,
        640,
        641,
        642,
        643,
        649,
        650,
        651,
        652,
        653,
        654,
        660,
        671,
        672,
        674,
        675,
        676,
        683,
        686,
        688,
        695,
        848,
        849,
        858,
        859,
        860,
        861,
        865,
        866,
        869,
        870,
        871,
        872,
        877,
        878,
        880,
        881,
        882,
        883,
        884,
        889,
        891,
        892,
        893,
        894,
        895,
        901,
        904,
        906,
        936,
        947,
        958,
        959,
        486,
        487,
        488,
        495,
        496,
        497,
        498,
        499,
        505,
        506,
        507,
        508,
        509,
        510,
        511,
        517,
        518,
        519,
        520,
        521,
        522,
        528,
        530,
        531,
        532,
        533,
        534,
        539,
        540,
        542,
        543,
        544,
        545,
        550,
        551,
        554,
        555,
        556,
        557,
        561,
        562,
        563,
        566,
        567,
        568,
        573,
        574,
        578,
        580,
        595,
        597,
        969,
        970,
        979,
        980,
        981,
        985,
        986,
        987,
        990,
        991,
        992,
        993,
        997,
        998,
        1001,
        1002,
        1003,
        1004,
        1009,
        1010,
        1014,
        1016,
        1068,
        1079,
        377,
        378,
        379,
        385,
        386,
        387,
        388,
        389,
        390,
        396,
        398,
        399,
        400,
        401,
        402,
        407,
        408,
        410,
        411,
        412,
        413,
        418,
        419,
        422,
        423,
        424,
        425,
        429,
        430,
        431,
        434,
        435,
        436,
        440,
        441,
        442,
        446,
        447,
        448,
        451,
        452,
        453,
        454,
        458,
        459,
        1090,
        1100,
        1101,
        1102,
        1105,
        1106,
        1107,
        1111,
        1112,
        1113,
        1117,
        1118,
        1119,
        1124,
        1200,
        1211,
        1221,
        1222,
        1225,
        1226,
        1227,
        1228,
        1234,
        243,
        244,
        245,
        246,
        247,
        253,
        254,
        255,
        256,
        257,
        258,
        264,
        266,
        267,
        268,
        269,
        270,
        275,
        276,
        278,
        279,
        280,
        281,
        286,
        287,
        290,
        291,
        292,
        293,
        297,
        298,
        299,
        302,
        303,
        304,
        308,
        309,
        310,
        314,
        315,
        316,
        319,
        320,
        321,
        322,
        326,
        327,
        330,
        331,
        332,
        333,
        338,
        339,
        341,
        342,
        343,
        344,
        345,
        350,
        353,
        354,
        355,
        356,
        362,
        122,
        123,
        124,
        125,
        126,
        132,
        134,
        135,
        136,
        137,
        138,
        143,
        144,
        146,
        147,
        148,
        149,
        154,
        155,
        158,
        159,
        160,
        161,
        165,
        166,
        167,
        170,
        171,
        172,
        176,
        177,
        178,
        182,
        183,
        184,
        187,
        188,
        189,
        190,
        194,
        195,
        198,
        199,
        200,
        201,
        206,
        207,
        209,
        210,
        211,
        212,
        213,
        218,
        220,
        221,
        222,
        223,
        224,
        230,
        231,
        232,
        233,
        234,
        235,
        236,
        694,
        705,
        706,
        716,
        717,
        718,
        485,
        584,
        585,
        586,
        596,
        364,
        365,
        366,
        367,
        374,
        375,
        376,
        463,
        464,
        465,
        470,
        474,
        475,
        476,
        477,
    ),
    14: (
        737,
        738,
        739,
        740,
        741,
        746,
        748,
        749,
        750,
        751,
        753,
        759,
        761,
        762,
        763,
        765,
        770,
        771,
        774,
        775,
        776,
        777,
        781,
        782,
        783,
        787,
        788,
        789,
        616,
        617,
        618,
        619,
        620,
        626,
        627,
        628,
        629,
        630,
        631,
        632,
        638,
        639,
        641,
        642,
        643,
        649,
        650,
        651,
        654,
        655,
        656,
        660,
        661,
        662,
        663,
        667,
        668,
        671,
        672,
        673,
        674,
        675,
        680,
        849,
        536,
        407,
        409,
        414,
        415,
        419,
        429,
        430,
        431,
        433,
        434,
        727,
        728,
        729,
        752,
        764,
        793,
        795,
        801,
        806,
        826,
        837,
        838,
        606,
        607,
        608,
        644,
        683,
        685,
        686,
        696,
        699,
        705,
        717,
        848,
        858,
        859,
        860,
        861,
        866,
        867,
        869,
        870,
        871,
        872,
        873,
        879,
        880,
        881,
        882,
        883,
        884,
        885,
        891,
        892,
        894,
        895,
        896,
        897,
        903,
        908,
        916,
        958,
        485,
        486,
        487,
        488,
        495,
        496,
        497,
        498,
        499,
        500,
        506,
        508,
        509,
        510,
        511,
        512,
        517,
        518,
        521,
        522,
        523,
        524,
        528,
        529,
        530,
        534,
        535,
        539,
        540,
        541,
        542,
        547,
        548,
        550,
        551,
        552,
        553,
        554,
        560,
        561,
        562,
        563,
        564,
        565,
        566,
        573,
        575,
        576,
        578,
        969,
        970,
        979,
        980,
        981,
        982,
        986,
        987,
        990,
        991,
        992,
        993,
        994,
        999,
        1001,
        1002,
        1003,
        1004,
        1005,
        1006,
        1015,
        1018,
        1079,
        365,
        367,
        376,
        377,
        378,
        379,
        385,
        386,
        388,
        389,
        390,
        391,
        396,
        397,
        398,
        401,
        402,
        403,
        408,
        410,
        418,
        420,
        421,
        422,
        427,
        432,
        440,
        442,
        443,
        444,
        445,
        446,
        451,
        452,
        455,
        456,
        457,
        458,
        468,
        469,
        1090,
        1100,
        1101,
        1102,
        1106,
        1107,
        1108,
        1111,
        1112,
        1113,
        1114,
        1119,
        1120,
        1125,
        1211,
        1221,
        1222,
        1223,
        1226,
        1227,
        1228,
        1235,
        243,
        244,
        245,
        246,
        247,
        253,
        255,
        256,
        257,
        258,
        259,
        264,
        265,
        268,
        269,
        270,
        271,
        275,
        276,
        277,
        281,
        282,
        283,
        286,
        287,
        288,
        289,
        294,
        295,
        297,
        298,
        299,
        300,
        301,
        307,
        308,
        309,
        310,
        311,
        312,
        313,
        319,
        320,
        322,
        323,
        324,
        325,
        330,
        331,
        332,
        335,
        336,
        337,
        341,
        342,
        343,
        344,
        348,
        349,
        353,
        354,
        355,
        356,
        361,
        122,
        123,
        124,
        125,
        126,
        132,
        133,
        135,
        136,
        137,
        138,
        143,
        144,
        145,
        148,
        149,
        150,
        154,
        155,
        156,
        157,
        161,
        162,
        165,
        166,
        167,
        168,
        169,
        174,
        176,
        177,
        178,
        179,
        180,
        181,
        187,
        189,
        190,
        191,
        192,
        193,
        198,
        199,
        202,
        203,
        204,
        205,
        209,
        210,
        211,
        215,
        216,
        217,
        220,
        221,
        222,
        223,
        228,
        229,
        231,
        232,
        233,
        234,
        235,
        241,
        716,
        584,
        585,
        589,
        595,
        596,
        597,
        364,
        366,
        374,
        375,
        463,
        464,
        474,
        475,
        476,
        482,
    ),
}


def normals(p):
    return (
        [(1, y, z) for y in range(p) for z in range(p)]
        + [(0, 1, z) for z in range(p)]
        + [(0, 0, 1)]
    )


@lru_cache(None)
def affine_profile(es):
    p = len(es)
    return min(
        tuple(es[(a + t * i) % p] for i in range(p))
        for a in range(p)
        for t in range(1, p)
    )

FRAME = (0, 1, 11, 121)
FOURS = (10, 8, 7, 6, 5)
TRIPLES = (12, 10, 9, 7, 6)
CORES = tuple(FRAME[:i] for i in range(5)) + tuple((0, 1, 11, t) for t in (12, 13, 14))


def relation(x):
    a, b, c = space(11, 3).coords[x]
    return ((a+b+c-1) % 11, -a % 11, -b % 11, -c % 11, 1)


@lru_cache(None)
def circuit_key(ell, vec):
    return min(
        tuple(sorted(t*v % 11 for v in vec[:ell])) +
        tuple(sorted(t*v % 11 for v in vec[ell:]))
        for t in range(1, 11)
    )


def marked_seeds(ell, weight):
    g = space(11, 3)
    frame = tuple((x, 10 if i < ell else weight) for i, x in enumerate(FRAME))
    seen = {}
    for x in range(g.size):
        if x in FRAME:
            continue
        key = circuit_key(ell, relation(x))
        if key not in seen:
            seq = frame + ((x, weight),)
            seen[key] = seq if g.sequence(seq) is not None else None
    return [s for s in seen.values() if s is not None]


def heavy_jobs(ell, weight, count=None):
    # Every spanning completion has a five-subset of least (pool size, index).
    g = space(11, 3)
    ranks = {}
    work = []
    if count is None:
        count = (FOURS if weight == 4 else TRIPLES)[ell] + 1
    for seq in marked_seeds(ell, weight):
        x = seq[-1][0]
        pool = g.full ^ sum(g.bit[v] for v, _ in seq)
        pool = g.layers(g.sequence(seq), seq[ell:], (pool,)*weight)[-1]
        ranks[circuit_key(ell, relation(x))] = (pop(pool), x)
        work.append((seq, pool))
    for seq, pool in work:
        x = seq[-1][0]
        order = ranks[circuit_key(ell, relation(x))]
        u = relation(x) + (0,)
        remaining = 0
        for y in bits(pool):
            v = relation(y)[:4] + (0, 1)
            good = True
            for j in range(ell, 5):
                if u[j] == v[j] == 0:
                    continue
                rel = tuple((u[j]*v[i]-v[j]*u[i]) % 11 for i in range(6) if i != j)
                if ranks[circuit_key(ell, rel)] < order:
                    good = False
                    break
            if good:
                remaining |= g.bit[y]
        yield ("heavy", (seq, count-5+ell, weight, remaining))


def heavy_witnesses():
    g = space(11, 3)
    for ell in range(4):
        for w,cap in ((3,TRIPLES[ell]), (4,FOURS[ell])):
            if w == 3 and ell in (1, 2):
                sites = {
                    1: (0,1,11,121,148,220,202,151,134,106,47),
                    2: (0,1,11,121,147,236,238,146,124,76,68),
                }[ell]
                seq = tuple((v, 10 if j<ell else w) for j,v in enumerate(sites))
            else:
                def best(i):
                    return max(PLANAR_WITNESSES[i],
                               key=lambda s: sum(w<=m<10 for x,m in s))
                seq = tuple((v,10 if m==10 else w) for v,m in best(ell) if m>=w)
                seq += tuple((v+121,w) for v,m in best(0) if m>=w)
            check(sum(m==w for _,m in seq)==cap and g.sequence(seq) is not None,
                  "sharp marked-pile attainment")
    four_cases = (
        (121, (1322,1310,1312,1321,1049), (1322,1321,1312,958,949,706)),
        (12, (121,1321,1221,1244,1223), (121,1321,1288,1157,842,754)),
        (13, (121,1230,1234,1226,1211), (121,802,1230,1231,900,794)),
        (14, (121,1231,1235,1226,1211), (121,802,1011,1008,793,676)),
    )
    for t, four, three in four_cases:
        for w, extra in ((4,four),(3,three)):
            seq = tuple((v,10) for v in (0,1,11,t)) + tuple((v,w) for v in extra)
            check(g.sequence(seq) is not None, "four-anchor attainment")


def bedrock_jobs():
    g = space(11,3)
    five = spanning_five(g,10)
    six = next_orbits(g,five)
    seven = next_orbits(g,six)
    check(tuple(map(len,(five,six,seven)))==(15,360,2608), "anchor orbit coverage")
    check({v[-1] for v in five} == set(FIVE_CUTS) | set(ORBIT_FILTERS), "five-anchor cover")
    for i in range(0,len(seven),24):
        yield ("seven", seven[i:i+24])
    for i in range(0,len(six),8):
        yield ("six", six[i:i+8])
    for a in five:
        yield ("five", a[-1])
    yield ("square", ())
    for ell,ws in PLANAR_WITNESSES.items():
        for h in excluded_boundary([hist_of(s) for s in ws]):
            if ell+sum(h)>=17:
                continue
            if ell+sum(h)<11:
                yield ("front",(ell,h,None,None))
                continue
            w=[10]*ell+sorted_lights(h)
            for line in line_orbits():
                weights=sorted((m for _,m in line),reverse=True)
                if weights[:2]!=w[:2] or w[1]==1 and len(w)-1>12*(len(line)-1):
                    continue
                windows = (None,)
                if h==(0,0,1,14) or ell==1 and h==(0,0,0,11):
                    windows = tuple((1<<j)-(1<<i) for i,j in
                                    ((11,32),(32,54),(54,76),(76,98),(98,121)))
                for window in windows:
                    yield ("front",(ell,h,line,window))


def subproblem(task):
    tag,data = task
    g=space(11,3)
    if tag=="heavy":
        seq, count, weight, pool = data
        check(not uniform_extension(g,seq,count,weight,pool), "marked uniform extension")
    elif tag=="square":
        check(squarefree(11,17) is None,"planar support")
    elif tag=="front":
        check(not typed_exists(space(11,2),*data),"exterior planar boundary")
    elif tag=="five":
        replay_five_11(data)
    elif tag=="six":
        for seq in data:
            replay_six_11(seq)
    elif tag=="seven":
        for seq in data:
            check(not bounded_extension(g,projection_bounds(11),seq,10)[0],"seven anchors")
    elif tag=="slab":
        test_slab(*data)
    elif tag=="fixed":
        test_fixed(*data)
    else:
        raise ValueError("unknown subproblem")
    return True


def all_jobs():
    for ell in (4,3,2,1,0):
        for w in (4,3):
            if ell<4:
                yield from heavy_jobs(ell,w)
            else:
                for x in (121,12,13,14):
                    seq=tuple((v,10) for v in (0,1,11,x))
                    need=(FOURS if w==4 else TRIPLES)[4]+1
                    if x!=121:
                        seq+=((121,w),)
                        need-=1
                    yield ("heavy",(seq,need,w,None))
    yield from bedrock_jobs()

@lru_cache(None)
def plane_shapes_18(mass=18):
    """Normalize the two heaviest collinear sites and a heaviest point off their line."""
    g = space(11,2)
    result = set()
    histograms = set()
    for a,b,c,d in product(range(mass//4+1),range(mass//3+1),range(mass//2+1),range(17)):
        h = (a,b,c,d)
        if 4*a+3*b+2*c+d==mass and any(below(h,hist_of(s)) for s in PLANAR_WITNESSES[0]):
            histograms.add(h)
    # A planar 18-slice cannot have five fourfolds.
    def canonical(seq):
        triples = []
        for (o,i),(a,j),(b,k) in permutations(seq,3):
            ox,oy=g.coords[o]
            x,y=a%11-ox,a//11-oy
            u,v=b%11-ox,b//11-oy
            det=(x*v-u*y)%11
            if det:
                triples.append(((i,j,k),o,x,y,u,v,pow(det,-1,11)))
        best=max(e[0] for e in triples)
        forms=[]
        for weights,o,x,y,u,v,inv in triples:
            if weights!=best:
                continue
            coords=[]
            for site,weight in seq:
                a,b=site%11-o%11,site//11-o//11
                image=(a*v-u*b)*inv%11+11*((x*b-y*a)*inv%11)
                coords.append((weight,image))
            forms.append(tuple(sorted(coords)))
        return min(forms)
    def visit(seq,rows,rest,free,last):
        if not rest:
            result.add(canonical(seq))
            return
        w=rest[0]
        candidates=g.layers(rows,seq,(free,)*w)[-1] & ~((2<<last)-1) if last>=0 else g.layers(rows,seq,(free,)*w)[-1]
        if pop(candidates)<rest.count(w):
            return
        for x in bits(candidates):
            visit(seq+((x,w),),g.insert(rows,x,w),rest[1:],free^g.bit[x],
                  x if len(rest)>1 and rest[1]==w else -1)
    for h in histograms:
        ws=sorted_lights(h)
        for line in line_orbits():
            lw=sorted((w for x,w in line),reverse=True)
            if lw[:2]!=ws[:2]:
                continue
            rest=ws.copy()
            for w in lw:
                if w not in rest:
                    break
                rest.remove(w)
            else:
                if not rest:
                    continue
                seq=line+((11,rest[0]),)
                rows=g.sequence(seq)
                if rows is not None:
                    visit(seq,rows,rest[1:],g.full^4095,-1)
    check(len(result)=={17:1142,18:61,19:1}[mass],"affine types of heavy light slices")
    return tuple(tuple((v,w) for w,v in shape) for shape in sorted(result))


@lru_cache(None)
def linear_maps():
    g=space(11,2)
    maps=[]
    for a,b,c,d in product(range(11),repeat=4):
        if (a*d-b*c)%11:
            maps.append(bytes((a*x+b*y)%11+11*((c*x+d*y)%11) for x,y in g.coords))
    check(len(maps)==13200,"planar linear group")
    return tuple(maps)


@lru_cache(None)
def translate_support_bound(mask, size):
    g=space(11,2)
    holes=g.full^mask
    if pop(holes)<size:
        return 0
    delta=sum(g.bit[v] for v in range(121) if pop(holes & g.shift(holes,v))>=size)
    bound=pop(delta)
    if bound<=1:
        return bound
    for a,b in [(1,i) for i in range(11)]+[(0,1)]:
        lines=[0]*11
        for x in bits(delta):
            u,v=g.coords[x]
            lines[(a*u+b*v)%11]+=1
        bound=min(bound,sum(min(n,4) for n in lines))
    return bound


def outside_cap(layers, f, t):
    base=0
    threes=0
    fours=0
    total=0
    for row in layers:
        a,b,c,d=(min(x,cap) for x,cap in zip(row,(16,8,6,5)))
        base+=min(16,a+b)
        threes+=c
        fours+=d
        total+=min(20,a+b+c+d)
    return min(total,base+min(t,threes)+min(f,fours))


def coarse_slabs(A,B,f,t):
    rows=[]
    for h in range(2,11):
        row=[]
        cap=16
        for m in range(1,5):
            for k in (11-m,m+1):
                j=k*h%11
                if j<=k:
                    a,b=A[k-j],B[j]
                    cap=min(cap,translate_support_bound(a,pop(b)),
                            translate_support_bound(b,pop(a)))
            row.append(cap)
        rows.append(row)
    return outside_cap(rows,f,t)


@lru_cache(None)
def shift_bytes(mask,k):
    g=space(11,2)
    inv=pow(k,-1,11)
    holes=g.dilate(g.full^mask,inv)
    return tuple(g.shift(holes,g.mul[inv][y]).to_bytes(16,"little") for y in range(121))


def price_orientations(A,B,f,t,needed,maps):
    """Each 128-bit digit follows a different relative linear transformation."""
    g=space(11,2)
    width=len(maps)
    full=int.from_bytes(g.full.to_bytes(16,"little")*width,"little")
    layers=[[[] for _ in range(9)] for _ in maps]
    @lru_cache(None)
    def moved(mask,k,y):
        table=shift_bytes(mask,k)
        return int.from_bytes(b"".join(table[M[y]] for M in maps),"little")
    for h in range(2,11):
        active=full
        for m in range(1,5):
            for k in (11-m,m+1):
                j=k*h%11
                if j>k or not active:
                    continue
                a,b=A[k-j],B[j]
                if pop(a)+pop(b)>121:
                    active=0
                else:
                    for y in bits(b):
                        active &= moved(a,k,y)
                        if not active:
                            break
            data=active.to_bytes(width*16,"little")
            for i,rr in enumerate(layers):
                rr[h-2].append(pop(int.from_bytes(data[16*i:16*i+16],"little")))
    check(all(outside_cap(rr,f,t)<needed for rr in layers),"two-plane extension")


@lru_cache(None)
def slab_jobs():
    g=space(11,2)
    shapes=plane_shapes_18()
    jobs=[]
    for i,first in enumerate(shapes+tuple(tuple((x,10) for x in (0,1,11,11+t)) for t in (1,2,3))):
        core=i>=len(shapes)
        second=shapes if core else shapes[:i+1]
        a=g.sequence(first)
        hard=[]
        for j,bseq in enumerate(second):
            f=(5 if core else 10)-sum(w==4 for x,w in first+bseq)
            t=(6 if core else 12)-sum(3<=w<=4 for x,w in first+bseq)
            if min(f,t)<0:
                continue
            b=g.sequence(bseq)
            need=31 if core else 51
            if coarse_slabs(a,b,f,t)>=need:
                hard.append((j,f,t,need))
        if hard:
            jobs.append((first,tuple(hard)))
    return tuple(jobs)


def test_slab(first,hard):
    g=space(11,2)
    A=g.sequence(first)
    shapes=plane_shapes_18()
    maps=linear_maps()
    for j,f,t,need in hard:
        B=g.sequence(shapes[j])
        for s in range(0,len(maps),176):
            price_orientations(A,B,f,t,need,maps[s:s+176])

SECTOR = (0,1,10,2,9,3,8,4,7,5,6)
UNIT = 10**6


def integer_directions():
    # Disjoint intervals for the five ordered real roots of the cyclotomic trace polynomial.
    c = (1000000,841254,415415,-142315,-654861,-959493)
    def sign_at(a):
        x = Fraction(2*a, UNIT)
        return x**5+x**4-4*x**3-3*x**2+3*x+1
    # tan(pi/11)<3/10 follows from (1-cos(2pi/11))/(1+cos(2pi/11)).
    check(100*(UNIT-(c[1]-1))<9*(UNIT+c[1]-1),"angular half-sector")
    s = [0]
    for a in c[1:]:
        check(sign_at(a-1)*sign_at(a+1)<0, "cyclotomic root isolation")
        b = isqrt(UNIT**2-a*a)
        for d in (a-1,a+1):
            check((b-6)**2 <= UNIT**2-d*d <= (b+6)**2, "sine interval")
        s.append(b)
    return tuple((c[min(i,11-i)], s[min(i,11-i)]*(1 if i<6 else -1)) for i in SECTOR)


@lru_cache(None)
def packed_polynomials(n):
    w = comb(n,11).bit_length()+2
    block = 11*w
    mask = (1<<block)-1
    @lru_cache(32768)
    def fields(start, word):
        if not word:
            return (1,)+(0,)*11
        if not word[-1]:
            return fields(start,word[:-1])
        old = fields(start,word[:-1]+(word[-1]-1,))
        shift = SECTOR[start+len(word)-1]*w
        return (1,) + tuple(a+(((b<<shift)&mask)|(b>>(block-shift)))
                            for a,b in zip(old[1:],old))
    @lru_cache(32768)
    def half(start,word):
        rows=fields(start,word)
        if start:
            rows=tuple((a>>w)|((a&((1<<w)-1))<<(10*w)) for a in rows)
        return sum(a<<(block*k) for k,a in enumerate(rows))
    def zero(q):
        value=half(0,tuple(q[:5]))*half(5,tuple(q[5:]))
        return (value>>(131*w)) & ((1<<w)-1)
    return zero


# (mass, ordinary cap, permitted exceptional excess, radius, dual denominator)
SPECTRAL_CASES = ((91,16,0,52,350000),(95,17,1,55,357001),
                  (94,17,1,54,340000),(93,17,1,54,306000))


def spectral_low(case):
    n,b,e,T,K=case
    rest=n
    largest=[]
    for i in range(11):
        a=min(rest,b+(e if i==0 else 0))
        largest.append(a)
        rest-=a
    check(rest==0,"packed masses")
    d=Fraction(11*sum(a*a for a in largest)-n*n,2)
    cost=cycle_cost(11,Fraction(T),d)
    check(K*cost<=factorial(11)*comb(n,11), ("low-radius Farkas price",case,cost))


def spectral_high(case,first,collect=False):
    n,b,e,T,K=case
    B=comb(n,11)
    cc=integer_directions()
    q=[0]*11
    zero=packed_polynomials(n)
    left_sq=(T*UNIT-8*n)**2
    @lru_cache(None)
    def suffix(i,remaining,surplus):
        x=y=0
        for j in range(i,11):
            a=min(remaining,b+surplus)
            surplus=0
            remaining-=a
            x+=a*cc[j][0]
            y+=a*cc[j][1]
        return x,y
    leaves=0
    exceptional=set()
    @lru_cache(None)
    def wedge_bounds(i,remaining,surplus):
        def largest(values):
            rem=remaining
            total=0
            for k,v in enumerate(sorted(values,reverse=True)):
                take=min(rem,b+(surplus if k==0 else 0))
                total+=take*v
                rem-=take
                if not rem:
                    break
            return total
        rest=cc[i:]
        return (largest([v for u,v in rest]),largest([3*u-10*v for u,v in rest]),
                largest([20*u+3*v for u,v in rest]))

    def visit(i,rem,eleft,x,y,square):
        nonlocal leaves
        u,v=suffix(i,rem,eleft)
        if (x+u)**2+(y+v)**2<=left_sq:
            return
        if i>=4:
            y_max,edge_max,radial_max=wedge_bounds(i,rem,eleft)
            if (y+y_max < -6*n or 3*x-10*y+edge_max < -63*n or
                    20*x+3*y+radial_max < 20*T*UNIT-38*n):
                return
        if i==11:
            leaves+=1
            H=11*zero(q)-B
            D=11*square-n*n
            if K*H+D*B<0:
                check(collect, ("high-radius Farkas price",case,tuple(q)))
                scalar=[0]*11
                for v,r in zip(q,SECTOR):
                    scalar[r]=v
                exceptional.add(canonical_word(scalar))
            return
        low=max(0,rem-(10-i)*b-eleft)
        high=min(b+eleft,rem)
        for a in range(low,high+1):
            rest=rem-a
            ee=eleft-max(0,a-b)
            if rest>(10-i)*b+(ee if i<10 else 0):
                continue
            q[i]=a
            visit(i+1,rest,ee,x+a*cc[i][0],y+a*cc[i][1],square+a*a)
    prefix=(first,) if isinstance(first,int) else first
    eleft=e
    for i,a in enumerate(prefix):
        check(0<=a<=b+eleft,"priced prefix")
        eleft-=max(0,a-b)
        q[i]=a
    rem=n-sum(prefix)
    if 0<=rem<=(11-len(prefix))*b+eleft:
        visit(len(prefix),rem,eleft,sum(a*cc[i][0] for i,a in enumerate(prefix)),
              sum(a*cc[i][1] for i,a in enumerate(prefix)),sum(a*a for a in prefix))
    return (leaves,exceptional) if collect else leaves


def direct_scalar(q,kmax):
    rows=[[0]*11 for _ in range(kmax+1)]
    rows[0][0]=1
    for i,count in enumerate(q):
        for _ in range(count):
            for k in range(kmax,0,-1):
                before=rows[k-1]
                for r in range(11):
                    rows[k][(r+i)%11]+=before[r]
    return rows


def gauss(A,b):
    rows=[list(map(Fraction,row)) + [Fraction(t)] for row,t in zip(A,b)]
    n=len(b)
    for j in range(n):
        pivot=next(i for i in range(j,n) if rows[i][j])
        rows[j],rows[pivot]=rows[pivot],rows[j]
        a=rows[j][j]
        rows[j]=[Fraction(x, a) for x in rows[j]]
        for i in range(n):
            if i!=j and rows[i][j]:
                a=rows[i][j]
                rows[i]=[x-a*y for x,y in zip(rows[i],rows[j])]
    return tuple(row[-1] for row in rows)


def centered_face():
    cols=[[1] for _ in CENTER_FACE]
    for q,col in zip(CENTER_FACE,cols):
        check(sum(q)==87 and max(q[0]+4,*q[1:])<=16,"centered column capacity")
        rows=direct_scalar(q,11)
        col.extend(133*(11*r[0]-comb(87,k)) for k,r in enumerate(rows[1:],1))
    rhs=[1]+[0 if k==6 else -comb(87,k) for k in range(1,12)]
    dual=gauss(list(zip(*cols)),rhs)
    check(min(dual)>0 and [sum(w*x for w,x in zip(dual,row)) for row in zip(*cols)]==rhs,
          "strictly positive centered basic solution")
    energy=Fraction(0)
    total=Fraction(0)
    for q,w in zip(CENTER_FACE,dual):
        full=(q[0]+4,)+q[1:]
        rows=direct_scalar(full,11)
        total+=w*(11*rows[11][0]-comb(91,11))
        energy+=w*(11*sum(z*z for z in full)-91**2)
    check(133*total==-comb(91,11),"padded centered trace")
    m2=Fraction(133*energy+91**2, 1331)
    check(m2>267,"global second moment separates the centered face")
    return m2


def moment_max(n,f,t):
    return max(16*a+9*c+4*d+(n-4*a-3*c-2*d)
               for a in range(min(f,n//4)+1)
               for c in range(min(t-a,(n-4*a)//3)+1)
               for d in range((n-4*a-3*c)//2+1))

CENTER_FACE = ((12, 16, 16, 5, 1, 0, 0, 0, 6, 15, 16), (0, 7, 16, 16, 0, 0, 0, 16, 16, 16, 0), (7, 0, 0, 0, 0, 0, 16, 16, 16, 16, 16), (12, 16, 0, 0, 16, 15, 0, 12, 16, 0, 0), (12, 0, 0, 16, 0, 12, 16, 0, 16, 15, 0), (0, 0, 16, 16, 12, 0, 0, 11, 16, 16, 0), (12, 0, 0, 16, 16, 0, 8, 16, 3, 0, 16), (12, 16, 0, 16, 9, 0, 16, 0, 2, 16, 0), (0, 16, 16, 16, 16, 16, 7, 0, 0, 0, 0), (0, 16, 16, 16, 0, 0, 1, 16, 16, 6, 0), (0, 0, 0, 0, 11, 16, 16, 16, 16, 12, 0), (0, 11, 16, 16, 16, 16, 12, 0, 0, 0, 0))


def canonical_word(q):
    return min(tuple(q[(a+b*i)%11] for i in range(11)) for a in range(11) for b in range(1,11))


FAN_CASES=tuple((n,17,1,n-40,1331*moment_max(n,10,12)-n*n+1) for n in (91,92,93,94))

PLANE_LIGHT = (20,14,10,5,0)


@lru_cache(None)
def anchor_plane_bounds(core):
    g=space(11,3)
    return tuple((mask,PLANE_LIGHT[sum(bool(mask & g.bit[a]) for a in core)])
                 for mask in spatial_planes(11))


def fixed_jobs():
    g=space(11,3)
    for t in (12,13,14,121):
        core=(0,1,11,t)
        sites=tuple((a,10) for a in core)
        A=g.sequence(sites)
        free=g.full^sum(g.bit[x] for x in core)
        root=g.layers(A,(),(free,)*4)[-1]
        cohorts=tuple(orbits(g,core,root)) if t==121 else ((121,0),)
        counts=0
        for x,orbit in cohorts:
            f=((x,4),)
            ys=tuple(bits(g.layers(g.insert(A,x,4),f,((root & ~g.bit[x]),)*4)[-1]))
            counts+=len(ys)
            for j in range(0,len(ys),32):
                yield ("fixed",(core,x,ys[j:j+32]))
            root &= ~orbit
        check(counts=={12:645,13:539,14:521,121:7595}[t],"fourfold flag census")


def color_capacity(g,rows,fixed,layers,quotas,needed):
    bounds=[min(pop(mask),cap) for mask,cap in zip(layers,quotas)]
    for rank,mask in enumerate(layers,1):
        if sum(bounds)<needed:
            break
        if bounds[rank-1]<=4:
            continue
        count=0
        while mask and count<bounds[rank-1]:
            count+=1
            group=mask
            while group:
                bit=group&-group
                mask^=bit
                group^=bit
                if group:
                    x=bit.bit_length()-1
                    after=g.insert(rows,x,rank)
                    compatible=g.layers(after,fixed+((x,rank),),(group,)*rank)[-1]
                    group^=compatible
        bounds[rank-1]=min(bounds[rank-1],count)
    return sum(bounds)


def test_fixed(core,x,ys):
    g=space(11,3)
    flats=anchor_plane_bounds(core)
    base=tuple((a,10) for a in core)+((x,4),)
    seed=g.sequence(base)
    free=g.full ^ sum(g.bit[a] for a,_ in base)
    for y in ys:
        fixed=((x,4),(y,4))
        rows=g.insert(seed,y,4)
        ranks=g.layers(rows,fixed,((free^g.bit[y]),)*4)
        quotas=(1331,1331,4,3)
        need=43
        if sum(min(pop(r),q) for r,q in zip(ranks,quotas))<need:
            continue
        flagged=g.bit[x]|g.bit[y]
        for i in range(0,len(flats),11):
            avail=sum(min(cap-4*pop(p&flagged),sum(pop(p&r) for r in ranks))
                      for p,cap in flats[i:i+11])
            if avail<need:
                break
        else:
            if color_capacity(g,rows,fixed,ranks,quotas,need)>=need:
                cuts=choose_cuts(ranks,fixed,flats,need,g)
                check(not light_search(g,core,fixed,4,need,cuts=cuts,quotas=quotas),
                      "length-91 fourfold flag")


def single_four(core,x):
    g=space(11,3)
    fixed=((x,4),)
    sites=tuple((a,10) for a in core)+fixed
    rows=g.sequence(sites)
    free=g.full^sum(g.bit[a] for a,_ in sites)
    ranks=g.layers(rows,fixed,(free,)*3)
    cuts=choose_cuts(ranks,fixed,anchor_plane_bounds(core),47,g)
    check(not light_search(g,core,fixed,3,47,cuts=cuts,quotas=(1331,1331,5)),
          "single additional fourfold")


def plane_nineteen():
    shapes=plane_shapes_18(19)
    g=space(11,2)
    a=g.sequence(shapes[0])
    check(tuple(pop(a[i]) for i in (7,8,9))==(116,120,120),"19-slice restricted sums")
    rules=[tuple(t for k in (2,3) for t in combinations_with_replacement(range(1,11),k)
                 if sum(t)%11==0 and t[-1]==h) for h in range(11)]
    def maximum(row):
        i=len(row)
        if i==11:
            return sum((0,1,4,20)[v] for v in row)
        best=0
        for v in range(4):
            after=row+(v,)
            if any(any(after[z]==3 for z in t) and
                   all(after[z]>=t.count(z) for z in t) for t in rules[i]):
                continue
            best=max(best,maximum(after))
        return best
    check(maximum((0,))==61,"outside a nineteen-term plane")


def interpolation_example():
    g=space(11,3)
    base_plane=next(s for s in PLANAR_WITNESSES[0] if hist_of(s)==(0,0,0,16))
    seq=tuple(base_plane)+((121,1),(122,1))
    rows=g.sequence(seq)
    check(rows is not None,"eighteen distinct block sites")
    evidence=[]
    for k in (2,3):
        pts={g.coords[v] for v in bits(rows[k])}
        evidence.append((len(pts),rank(pts,5,11),rank(pts,6,11)))
    return tuple(evidence)

@lru_cache(None)
def planar_profiles(n):
    witnesses=tuple(hist_of(s) for s in PLANAR_WITNESSES[0])
    return tuple((a,b,c,n-4*a-3*b-2*c)
                 for a in range(n//4+1) for b in range((n-4*a)//3+1)
                 for c in range((n-4*a-3*b)//2+1)
                 if any(below((a,b,c,n-4*a-3*b-2*c),h) for h in witnesses))


@lru_cache(None)
def plane_lines():
    g=space(11,2)
    return tuple(tuple(sum(g.bit[i] for i,(u,v) in enumerate(g.coords) if (a*u+b*v)%11==j)
                       for j in range(11)) for a,b in [(1,i) for i in range(11)]+[(0,1)])


@lru_cache(None)
def sheet_data(n):
    g=space(11,2)
    out=[]
    for S in plane_shapes_18(n):
        R=g.sequence(S)
        holes=tuple(121-pop(R[11-k]) for k in range(2,11))
        lines=tuple(max(sum(not line&R[11-k] for line in pen) for pen in plane_lines())
                    for k in range(2,11))
        out.append((S,R,hist_of(S),holes,lines))
    return tuple(out)


@lru_cache(None)
def sum_lower(m,r):
    r=min(r,m-r)
    if not r:
        return 1,1
    d=(m+3)//4
    U=max(1,min(11,1+r*(d-r))) if r<=d else 1
    if r==1:
        U=d
    if m>=17:
        U=min(pop(item[1][r]) for item in sheet_data(m))
    a,b=divmod(m,9)
    V=min(11,1-r+a*min(r,9)+min(r,b))
    return max(U,V), V


@lru_cache(None)
def load_requirements(q):
    choices=[[] for _ in range(9)]
    def visit(i,k,z,u,v):
        if not k or i==11:
            if 2<=k<=10 and z%11==0 and i==11:
                row=choices[k-2]
                if not any(a>=u and b>=v for a,b in row):
                    choices[k-2]=[(a,b) for a,b in row if a>u or b>v]+[(u,v)]
            if i==11:
                return
        for t in range(min(10-k,q[i])+1):
            a,b=sum_lower(q[i],t)
            visit(i+1,k+t,z+i*t,u+a-1,v+b-1)
    visit(1,0,0,1,1)
    return choices


@lru_cache(None)
def admissible_charts(q):
    out={}
    for i,w in enumerate(q):
        if w<17:
            continue
        costs=load_requirements(q[i:]+q[:i])
        out[i]=tuple(j for j,(_,_,h,holes,lines) in enumerate(sheet_data(w))
                     if all(not any(a>s and b>l for a,b in row)
                            for s,l,row in zip(holes,lines,costs)))
    return out


def additive_moment(q,opts,F,T):
    dp={(0,0):0}
    for i,n in enumerate(q):
        histograms={sheet_data(n)[j][2] for j in opts[i]} if i in opts else planar_profiles(n)
        result={}
        for a,c,d,s in histograms:
            moment=16*a+9*c+4*d+s
            for (f,t),old in dp.items():
                if f+a<=F and t+a+c<=T:
                    key=(f+a,t+a+c)
                    result[key]=max(result.get(key,0),old+moment)
        dp=result
    return max(dp.values(),default=0)


@lru_cache(131072)
def word_fails_price(q,moment):
    n=sum(q)
    B=comb(n,11)
    D=11*sum(x*x for x in q)-n*n
    H=11*packed_polynomials(n)(tuple(q[i] for i in SECTOR))-B
    return H*(1331*moment-n*n+1)+B*D<0


@lru_cache(None)
def minimum_layers(n):
    return tuple(min(sum(h[:end]) for h in planar_profiles(n)) for end in (4,3,2,1))


@lru_cache(None)
def coarse_grid(na,ia,nb,ib):
    A=sheet_data(na)[ia][1]
    B=sheet_data(nb)[ib][1]
    rows=[]
    for h in range(2,11):
        counts=[]
        cap=16
        for m in range(1,5):
            for k in (11-m,m+1):
                j=k*h%11
                if j<=k:
                    a,b=A[k-j],B[j]
                    cap=min(cap,translate_support_bound(a,pop(b)),translate_support_bound(b,pop(a)))
            counts.append(cap)
        rows.append(tuple(counts))
    return tuple(rows)


def grid_pair_plan(q,opts,F,T):
    best=None
    for i,j in combinations(opts,2):
        if q[j]>q[i]:
            i,j=j,i
        lo_t=sum(min(sum(sheet_data(q[z])[a][2][:2]) for a in opts[z]) for z in opts if z not in (i,j))
        lo_f=sum(min(sheet_data(q[z])[a][2][0] for a in opts[z]) for z in opts if z not in (i,j))
        pairs=[]
        for a in opts[i]:
            ha=sheet_data(q[i])[a][2]
            for b in opts[j]:
                hb=sheet_data(q[j])[b][2]
                if ha[0]+hb[0]+lo_f<=F and sum(ha[:2])+sum(hb[:2])+lo_t<=T:
                    pairs.append((q[i],a,q[j],b))
        if best is None or len(pairs)<len(best[0]):
            best=(pairs,tuple(q[(i+(j-i)*h)%11] for h in range(11)))
    return best


@lru_cache(None)
def difference_counts(mask):
    g=space(11,2)
    return tuple(pop(mask&g.shift(mask,d)) for d in range(121))


@lru_cache(None)
def images_of_vectors():
    mats=linear_maps()
    data=[[0]*121 for _ in range(121)]
    for j,M in enumerate(mats):
        bit=1<<j
        for v in range(1,121):
            data[v][M[v]] |= bit
    return data


@lru_cache(65536)
def permitted_maps(v,targets):
    line=images_of_vectors()[v]
    return sum(line[t] for t in bits(targets))


@lru_cache(65536)
def difference_test(A,B,s):
    g=space(11,2)
    C=g.full^A
    if pop(C)<pop(B) or pop(C)<s:
        return 0
    u=difference_counts(C)
    v=difference_counts(B)
    restrictions=[]
    table={}
    for d in range(1,121):
        if not v[d]:
            continue
        demand=max(v[d],s,min(11,s+v[d]-1))
        if demand not in table:
            targets=sum(g.bit[x] for x in range(1,121) if u[x]>=demand)
            table[demand]=(pop(targets),targets)
        count,X=table[demand]
        if count<120:
            restrictions.append((count,d,X))
    masks=(1<<13200)-1
    for count,d,X in sorted(restrictions):
        masks &= permitted_maps(d,X)
        if not masks:
            break
    return masks


def fast_orientations(A,B,q):
    possible=(1<<13200)-1
    hard=sorted((h for h in range(2,11) if q[h]),key=lambda h:-q[h])
    for h in hard:
        for m,need in enumerate(minimum_layers(q[h]),1):
            if not need:
                continue
            for k in (11-m,m+1):
                j=k*h%11
                if j<=k:
                    possible &= difference_test(A[k-j],B[j],need)
                    if not possible:
                        return 0
    return possible


@lru_cache(32768)
def mapped_mask(B,idx):
    g=space(11,2)
    if pop(B)>60:
        return g.full^mapped_mask(g.full^B,idx)
    M=linear_maps()[idx]
    return sum(g.bit[M[y]] for y in bits(B))


@lru_cache(65536)
def allowed_positions(a,b,k):
    g=space(11,2)
    if pop(a)+pop(b)>121:
        return 0
    if pop(a)<pop(b):
        a,b=b,a
    space_left=g.full
    H=g.full^a
    for x in bits(b):
        space_left &= g.shift(H,x)
        if not space_left:
            return 0
    return g.dilate(space_left,pow(-k,-1,11))


def placed_grid(A,B,idx,q,exact=False):
    g=space(11,2)
    hard=sorted((h for h in range(2,11) if q[h]),key=lambda h:-q[h])
    for h in hard:
        space_left=g.full
        count=0
        layers=[]
        for m in range(1,5):
            for k in (11-m,m+1):
                j=k*h%11
                if j<=k and space_left:
                    space_left &= allowed_positions(A[k-j],mapped_mask(B[j],idx),k)
            size=pop(space_left)
            count+=min(size,(16,8,6,5)[m-1])
            if count+(4-m)*size<q[h]:
                return False
            layers.append(space_left)
        if exact and not light_search(g,(),(),4,q[h],stack_caps=tuple(layers)):
            return False
    return True

@lru_cache(None)
def raised_sumsets(n,idx):
    S=sheet_data(n)[idx][0]
    return space(11,2).sequence(tuple((x,10 if w==4 else w) for x,w in S))


@lru_cache(None)
def raised_signature(n,idx):
    R=raised_sumsets(n,idx)
    if R is None:
        return None
    return tuple((121-pop(R[11-k]),max(sum(not line&R[11-k] for line in pen) for pen in plane_lines()))
                 for k in range(2,11))


@lru_cache(None)
def raised_profiles(n):
    return tuple(h for h in planar_profiles(n) if h[0]<=4 and
                 any(below((0,*h[1:]),hist_of(s)) for s in PLANAR_WITNESSES[h[0]]))


@lru_cache(None)
def raised_charts(q):
    opts={}
    for i,n in enumerate(q):
        if n<17:
            continue
        req=load_requirements(q[i:]+q[:i])
        ok=[]
        for idx in range(len(sheet_data(n))):
            sig=raised_signature(n,idx)
            if sig and all(not any(u>s and v>t for u,v in row) for row,(s,t) in zip(req,sig)):
                ok.append(idx)
        opts[i]=tuple(ok)
    return opts


def raised_moment(q,opts):
    dp={(0,0):0}
    for i,n in enumerate(q):
        choices={sheet_data(n)[j][2] for j in opts[i]} if i in opts else raised_profiles(n)
        dd={}
        for a,c,d,s in choices:
            for (f,t),old in dp.items():
                if f+a<=4 and t+c<=6:
                    key=(f+a,t+c)
                    dd[key]=max(dd.get(key,0),old+16*a+9*c+4*d+s)
        dp=dd
    return max((x for (f,t),x in dp.items() if f==4),default=0)


def raised_price(q):
    opts=raised_charts(q)
    if any(not r for r in opts.values()) or not word_fails_price(q,limited_moment(q,opts,11)):
        return False
    plan=grid_pair_plan(q,opts,4,10)
    if plan is None:
        return True
    pairs,qq=plan
    for n,a,m,b in pairs:
        A=raised_sumsets(n,a)
        B=raised_sumsets(m,b)
        moves=fast_orientations(A,B,qq)
        if any(placed_grid(A,B,i,qq) and placed_grid(A,B,i,qq,True) for i in bits(moves)):
            return True
    return False


def raised_opposite_jobs(word):
    opts=raised_charts(word)
    check(len(opts)==1,"single marked rich plane")
    i=next(iter(opts))
    def order(q):
        return min(q[1],q[10]),q[1],q[9],-q[2]
    q=max((tuple(word[(i+s*h)%11] for h in range(11)) for s in range(1,11)),key=order)
    for idx in opts[i]:
        yield ("raised-opposite",(q[0],idx,q))

@lru_cache(None)
def support_cap(mask):
    cap=min(20,4*pop(mask))
    if cap>8:
        cap=min(cap,min(sum(min(9,4*pop(mask&line)) for line in pen) for pen in plane_lines()))
    return cap


@lru_cache(None)
def layer_profiles(n):
    return tuple(sorted({tuple(sum(h[:end]) for end in (4,3,2,1)) for h in planar_profiles(n)}))


@lru_cache(2048)
def fixed_opposite_sheet(n,idx,raised):
    # The heaviest site in the opposite sheet is fixed at horizontal zero by a shear.
    g=space(11,2)
    S,A,hist,_,_=sheet_data(n)[idx]
    if raised:
        A=raised_sumsets(n,idx)
        check(A is not None,"legal restored base plane")
    # One opposite site is at horizontal zero. Keep all constraints at the fixed
    # base centers when the two nonzero heights supply equal numbers of terms.
    actual=tuple((a,10 if raised and w==4 else w) for a,w in S)
    forbidden=[0]*6
    for a,w in actual:
        outside=g.sequence(tuple((x,m) for x,m in actual if x!=a))
        for k in range(1,12):
            if w!=10 and w+1<k<11-w:
                continue
            for r in range(1,k//2+1):
                forbidden[r] |= g.shift(g.dilate(outside[k-2*r],10),g.mul[-k%11][a])
    for r in range(1,6):
        forbidden[r] |= g.dilate(A[11-2*r],10)
    pair_holes=g.full^A[9]
    C=pair_holes & ~g.dilate(forbidden[1],10)
    addmask=tuple(g.shift(pair_holes,g.mul[-1][x]) for x in range(121))
    return A,hist,tuple(forbidden),C,addmask


@lru_cache(16384)
def horizontal_table(holes,k):
    g=space(11,2)
    scale=pow(-k,-1,11)
    return pop(holes),tuple(g.dilate(g.shift(holes,y),scale) for y in range(121))


def one_sheet_check(n,idx,q,raised=False):
    g=space(11,2)
    A,hist,forbidden,C,addmask=fixed_opposite_sheet(n,idx,raised)
    need,opposite=q[1],q[10]
    check(opposite>0,"normalizing occupied opposite sheet")
    active=sorted((h for h in range(2,11) if q[h]),key=lambda h:(h!=10,-q[h]))
    tests={}
    tables={}
    for h in active:
        rr=[]
        for m in range(1,5):
            links=[]
            for k in (11-m,m+1):
                j=h*k%11
                if j>k:
                    continue
                tag=(k,j)
                if tag not in tables:
                    H=g.full^A[k-j]
                    tables[tag]=horizontal_table(H,k)
                links.append((tag,j))
            rr.append(links)
        tests[h]=rr

    @lru_cache(32768)
    def clip(tag,mask):
        nh,table=tables[tag]
        if pop(mask)>nh:
            return 0
        out=g.full
        while mask:
            bit=mask&-mask
            out &= table[bit.bit_length()-1]
            if not out:
                break
            mask^=bit
        return out

    def fits_others(rows,root_weight):
        for r in range(1,(min(5,10 if root_weight==4 else root_weight) if raised else 1)+1):
            if rows[r] & forbidden[r]:
                return False
        for h in active:
            layer=g.full
            counts=[]
            for m,groups in enumerate(tests[h],1):
                for tag,j in groups:
                    if layer:
                        layer &= clip(tag,rows[j])
                if h==10 and (m>root_weight or not layer&1):
                    layer=0
                counts.append(pop(layer))
                if sum(counts)+(4-len(counts))*counts[-1]<q[h]:
                    return False
            profiles=lower_options if h==10 else layer_profiles(q[h])
            if not any(all(x>=y for x,y in zip(counts,v)) for v in profiles):
                return False
        return True

    def visit(sites,rows,donors,ws,pool,last,ymask,root_weight):
        if sites and not fits_others(donors,root_weight):
            return False
        if not ws:
            return True
        w=ws[0]
        options=g.layers(rows,sites,(pool,)*w)[-1]
        if last>=0:
            options &= ~((2<<last)-1)
        if pop(options)<ws.count(w):
            return False
        for x in bits(options):
            Y=ymask&addmask[x]
            if pop(Y)*root_weight<opposite or support_cap(Y)<opposite:
                continue
            new=g.insert(rows,x,w)
            full_rows=g.insert(donors,x,10 if w==4 else w) if raised else new
            if visit(sites+((x,w),),new,full_rows,ws[1:],pool^g.bit[x],
                     x if len(ws)>1 and ws[1]==w else -1,Y,root_weight):
                return True
        return False

    if raised:
        plans=opposite_histograms(q,hist,11)
    else:
        plans={h:{4:layer_profiles(opposite)} for h in planar_profiles(need)
               if h[0]+hist[0]<=10 and sum(h[:2])+sum(hist[:2])<=12}
    for h,roots in plans.items():
        for root_weight,lower_options in roots.items():
            if visit((),g.zero,g.zero,tuple(sorted_lights(h)),C,-1,g.full,root_weight):
                return True
    return False


def price_geometry(q):
    opts=admissible_charts(q)
    if any(not row for row in opts.values()) or not word_fails_price(q,additive_moment(q,opts,10,12)):
        return False
    plan=grid_pair_plan(q,opts,10,12)
    if plan is None:
        return True
    pairs,qq=plan
    for na,a,nb,b in pairs:
        rows=coarse_grid(na,a,nb,b)
        if any(sum(min(c,cap) for c,cap in zip(row,(16,8,6,5)))<s for row,s in zip(rows,qq[2:])):
            continue
        A=sheet_data(na)[a][1]
        B=sheet_data(nb)[b][1]
        rr=fast_orientations(A,B,qq)
        if any(placed_grid(A,B,j,qq) and placed_grid(A,B,j,qq,True) for j in bits(rr)):
            return True
    return False


def opposite_jobs(word):
    opts=admissible_charts(word)
    i=max(opts,key=lambda i:(word[i],-len(opts[i])))
    j=max(range(1,11),key=lambda h:(min(word[(i+h)%11],word[(i-h)%11]),word[(i+h)%11]))
    q=tuple(word[(i+j*h)%11] for h in range(11))
    for idx in opts[i]:
        yield ("opposite",(q[0],idx,q))

CANDIDATE_WORDS = """
AAAAAJRSRRN
AAAAAJSRRRN
AAAAAKQSRRN
AAAAAKRRRRN
AAAAAKRRRSM
AAAAAKRRSPO
AAAAAKRRSQN
AAAAAKRRSRM
AAAAAKRSQRN
AAAAAKRSRPO
AAAAAKRSRQN
AAAAAKRSRRM
AAAAAKSQRRN
AAAAAKSRQRN
AAAAAKSRRPO
AAAAAKSRRQN
AAAAAKSRRRM
AAAAALQRRRN
AAAAALQRRSM
AAAAALQRSQN
AAAAALQRSRM
AAAAALQSQRN
AAAAALQSRPO
AAAAALQSRQN
AAAAALQSRRM
AAAAALRQRSM
AAAAALRQSQN
AAAAALRQSRM
AAAAALRRQRN
AAAAALRRQSM
AAAAALRRRPO
AAAAALRRRQN
AAAAALRRRRM
AAAAALRRRSL
AAAAALRRSOO
AAAAALRRSPN
AAAAALRRSQM
AAAAALRRSRL
AAAAALRSPRN
AAAAALRSQPO
AAAAALRSQQN
AAAAALRSQRM
AAAAALRSROO
AAAAALRSRPN
AAAAALRSRQM
AAAAALSQQRN
AAAAALSQRQN
AAAAALSQRRM
AAAAALSRPRN
AAAAALSRQQN
AAAAALSRQRM
AAAAALSRROO
AAAAALSRRPN
AAAAALSRRQM
AAAAAMPRRSM
AAAAAMPRSQN
AAAAAMPRSRM
AAAAAMPSRQN
AAAAAMPSRRM
AAAAAMQQRSM
AAAAAMQQSQN
AAAAAMQQSRM
AAAAAMQRQSM
AAAAAMQRRQN
AAAAAMQRRRM
AAAAAMQRSOO
AAAAAMQRSPN
AAAAAMQRSQM
AAAAAMQSQQN
AAAAAMQSQRM
AAAAAMQSROO
AAAAAMQSRPN
AAAAAMRPRSM
AAAAAMRPSRM
AAAAAMRQQSM
AAAAAMRQRQN
AAAAAMRQRRM
AAAAAMRQSPN
AAAAAMRRPSM
AAAAAMRRQQN
AAAAAMRRRPN
AAAAAMRRSON
AAAAAMRSPQN
AAAAAMRSQPN
AAAAAMRSRON
AAAAANPRSPN
AAAABJRRRSM
AAAABJRRSQN
AAAABJRRSRM
AAAABJRSQRN
AAAABJRSRQN
AAAABJRSRRM
AAAABJSRRQN
AAAABJSRRRM
AAAABKQRRSM
AAAABKQRSQN
AAAABKQRSRM
AAAABKQSRQN
AAAABKQSRRM
AAAABKRQRSM
AAAABKRQSRM
AAAABKRRQSM
AAAABKRRRQN
AAAABKRRRRM
AAAABKRRRSL
AAAABKRRSPN
AAAABKRRSQM
AAAABKRRSRL
AAAABKRSQQN
AAAABKRSQRM
AAAABKRSRPN
AAAABKRSRQM
AAAABKRSRRL
AAAABKSQRRM
AAAABKSRQRM
AAAABKSRRPN
AAAABKSRRQM
AAAABKSRRRL
AAAABLPRSRM
AAAABLPSRRM
AAAABLQQSRM
AAAABLQRRRM
AAAABLQRRSL
AAAABLQRSPN
AAAABLQRSQM
AAAABLQRSRL
AAAABLQSQRM
AAAABLQSRPN
AAAABLQSRQM
AAAABLQSRRL
AAAABLRQRRM
AAAABLRQRSL
AAAABLRQSQM
AAAABLRQSRL
AAAABLRRQRM
AAAABLRRQSL
AAAABLRRRQM
AAAABLRRRRL
AAAABLRRRSK
AAAABLRRSPM
AAAABLRRSQL
AAAABLRRSRK
AAAABLRSQQM
AAAABLRSQRL
AAAABLRSRPM
AAAABLRSRQL
AAAABLRSRRK
AAAABLSQRRL
AAAABLSRQRL
AAAABLSRRQL
AAAABLSRRRK
AAAABMOSRRM
AAAABMPRRSL
AAAABMPRSQM
AAAABMPRSRL
AAAABMPSRQM
AAAABMPSRRL
AAAABMQQRSL
AAAABMQQSRL
AAAABMQRRRL
AAAABMQRRSK
AAAABMQRSQL
AAAABMQRSRK
AAAABMQSRQL
AAAABMQSRRK
AAAABMRQRSK
AAAABMRQSRK
AAAABNORSRL
AAAACIRRSRM
AAAACIRSRRM
AAAACISRRRM
AAAACJQRSRM
AAAACJQSRRM
AAAACJRRRRM
AAAACJRRRSL
AAAACJRRSQM
AAAACJRRSRL
AAAACJRSQRM
AAAACJRSRQM
AAAACJRSRRL
AAAACJSRRQM
AAAACJSRRRL
AAAACKQRRSL
AAAACKQRSQM
AAAACKQRSRL
AAAACKQSRQM
AAAACKQSRRL
AAAACKRQSRL
AAAACKRRRRL
AAAACKRRRSK
AAAACKRRSQL
AAAACKRRSRK
AAAACKRSRQL
AAAACKRSRRK
AAAACLPRSRL
AAAACLQRSRK
AAAADIRRSRL
AAAADIRSRRL
AAAADJRRSRK
AAABAJRRSRM
AAABAJRSRRM
AAABAJSRRRM
AAABAKQSRRM
AAABAKRRRSL
AAABAKRRSQM
AAABAKRRSRL
AAABAKRSQRM
AAABAKRSRQM
AAABAKRSRRL
AAABAKSRRQM
AAABAKSRRRL
AAABALQRRSL
AAABALQRSRL
AAABALQSRRL
AAABALRQSRL
AAABALRRRRL
AAABALRRRSK
AAABALRRSQL
AAABALRRSRK
AAABALRSRQL
AAABALRSRRK
AAABAMQRSRK
AAABBJRRSRL
AAABBJRSRRL
AAABBKRRSRK
AAABJRRSRLB
AAABJRSRQMB
AAABJRSRRKC
AAABJRSRRLB
AAABJSRRRLB
AAABKQRSRLB
AAABKQSRRLB
AAABKRQSRLB
AAABKRRRRLB
AAABKRRRSJC
AAABKRRRSKB
AAABKRRSQLB
AAABKRRSRJC
AAABKRRSRKB
AAABKRSQRLB
AAABKRSRPMB
AAABKRSRQKC
AAABKRSRQLB
AAABKRSRRJC
AAABKSRRQLB
AAABKSRRRJC
AAABLQRSQLB
AAABLRRSRIC
AABAAKRRSRL
AABAAKRSRRL
AABAAKSRRRL
AABAALQRSRL
AABAALQSRRL
AABAKRRSRKB
AABAKRSRRKB
AABAKSRRRKB
AABALRRSRJB
""".split()

RAISED_N=85
RAISED_WORDS="""
AAAAAGRRSRK
AAAAAGRSRQL
AAAAAGRSRRK
AAAAAGSRRQL
AAAAAGSRRRK
AAAAAHQRSRK
AAAAAHQSRQL
AAAAAHQSRRK
AAAAAHRQRSK
AAAAAHRQSQL
AAAAAHRQSRK
AAAAAHRRQSK
AAAAAHRRRQL
AAAAAHRRRRK
AAAAAHRRRSJ
AAAAAHRRSOM
AAAAAHRRSPL
AAAAAHRRSQK
AAAAAHRRSRJ
AAAAAHRSPRL
AAAAAHRSQPM
AAAAAHRSQQL
AAAAAHRSQRK
AAAAAHRSRNN
AAAAAHRSROM
AAAAAHRSRPL
AAAAAHRSRQK
AAAAAHRSRRJ
AAAAAHSQRQL
AAAAAHSQRRK
AAAAAHSRPRL
AAAAAHSRQPM
AAAAAHSRQQL
AAAAAHSRQRK
AAAAAHSRRNN
AAAAAHSRROM
AAAAAHSRRPL
AAAAAHSRRQK
AAAAAHSRRRJ
AAAAAIPRSRK
AAAAAIPSRQL
AAAAAIPSRRK
AAAAAIQQRSK
AAAAAIQQSQL
AAAAAIQQSRK
AAAAAIQRQSK
AAAAAIQRRQL
AAAAAIQRRRK
AAAAAIQRRSJ
AAAAAIQRSOM
AAAAAIQRSPL
AAAAAIQRSQK
AAAAAIQRSRJ
AAAAAIQSPRL
AAAAAIQSQPM
AAAAAIQSQQL
AAAAAIQSQRK
AAAAAIQSROM
AAAAAIQSRPL
AAAAAIQSRQK
AAAAAIQSRRJ
AAAAAIRPRSK
AAAAAIRPSQL
AAAAAIRPSRK
AAAAAIRQQSK
AAAAAIRQRQL
AAAAAIRQRRK
AAAAAIRQRSJ
AAAAAIRQSOM
AAAAAIRQSPL
AAAAAIRQSQK
AAAAAIRQSRJ
AAAAAIRRPRL
AAAAAIRRPSK
AAAAAIRRQPM
AAAAAIRRQQL
AAAAAIRRQRK
AAAAAIRRQSJ
AAAAAIRRROM
AAAAAIRRRPL
AAAAAIRRRQK
AAAAAIRRRRJ
AAAAAIRRRSI
AAAAAIRRSMN
AAAAAIRRSNM
AAAAAIRRSOL
AAAAAIRRSPK
AAAAAIRRSQJ
AAAAAIRRSRI
AAAAAIRSORL
AAAAAIRSPPM
AAAAAIRSPQL
AAAAAIRSPRK
AAAAAIRSQNN
AAAAAIRSQOM
AAAAAIRSQPL
AAAAAIRSQQK
AAAAAIRSQRJ
AAAAAIRSRMN
AAAAAIRSRNM
AAAAAIRSROL
AAAAAIRSRPK
AAAAAIRSRQJ
AAAAAISPRQL
AAAAAISPRRK
AAAAAISQPRL
AAAAAISQQQL
AAAAAISQQRK
AAAAAISQROM
AAAAAISQRPL
AAAAAISQRQK
AAAAAISQRRJ
AAAAAISRORL
AAAAAISRPPM
AAAAAISRPQL
AAAAAISRPRK
AAAAAISRQOM
AAAAAISRQPL
AAAAAISRQQK
AAAAAISRQRJ
AAAAAISRRMN
AAAAAISRRNM
AAAAAISRROL
AAAAAISRRPK
AAAAAISRRQJ
AAAAAJORSRK
AAAAAJOSRQL
AAAAAJOSRRK
AAAAAJPQSRK
AAAAAJPRQSK
AAAAAJPRRQL
AAAAAJPRRRK
AAAAAJPRRSJ
AAAAAJPRSOM
AAAAAJPRSPL
AAAAAJPRSQK
AAAAAJPRSRJ
AAAAAJPSQQL
AAAAAJPSQRK
AAAAAJPSROM
AAAAAJPSRPL
AAAAAJPSRQK
AAAAAJPSRRJ
AAAAAJQPSRK
AAAAAJQQQSK
AAAAAJQQRQL
AAAAAJQQRRK
AAAAAJQQRSJ
AAAAAJQQSOM
AAAAAJQQSPL
AAAAAJQQSQK
AAAAAJQQSRJ
AAAAAJQRPSK
AAAAAJQRQQL
AAAAAJQRQRK
AAAAAJQRQSJ
AAAAAJQRROM
AAAAAJQRRPL
AAAAAJQRRQK
AAAAAJQRRRJ
AAAAAJQRSNM
AAAAAJQRSOL
AAAAAJQRSPK
AAAAAJQRSQJ
AAAAAJQSORL
AAAAAJQSPPM
AAAAAJQSPQL
AAAAAJQSPRK
AAAAAJQSQOM
AAAAAJQSQPL
AAAAAJQSQQK
AAAAAJQSQRJ
AAAAAJQSRMN
AAAAAJQSRNM
AAAAAJQSROL
AAAAAJQSRPK
AAAAAJROSRK
AAAAAJRPQSK
AAAAAJRPRQL
AAAAAJRPRRK
AAAAAJRPRSJ
AAAAAJRPSPL
AAAAAJRPSQK
AAAAAJRPSRJ
AAAAAJRQPSK
AAAAAJRQQQL
AAAAAJRQQRK
AAAAAJRQQSJ
AAAAAJRQROM
AAAAAJRQRPL
AAAAAJRQRQK
AAAAAJRQRRJ
AAAAAJRQSNM
AAAAAJRQSOL
AAAAAJRQSPK
AAAAAJRROSK
AAAAAJRRPQL
AAAAAJRRPRK
AAAAAJRRPSJ
AAAAAJRRQOM
AAAAAJRRQPL
AAAAAJRRQQK
AAAAAJRRRNM
AAAAAJRRROL
AAAAAJRRRPK
AAAAAJRRSLN
AAAAAJRRSMM
AAAAAJRRSNL
AAAAAJRRSOK
AAAAAJRSOQL
AAAAAJRSORK
AAAAAJRSPOM
AAAAAJRSPPL
AAAAAJRSPQK
AAAAAJRSQNM
AAAAAJRSQOL
AAAAAJRSQPK
AAAAAJRSRLN
AAAAAJRSRMM
AAAAAJRSRNL
AAAAAJRSROK
AAAAAJSORRK
AAAAAJSPQQL
AAAAAJSPQRK
AAAAAJSPRPL
AAAAAJSPRQK
AAAAAJSQPQL
AAAAAJSQPRK
AAAAAJSQQPL
AAAAAJSQQQK
AAAAAJSQRNM
AAAAAJSQROL
AAAAAJSQRPK
AAAAAJSROQL
AAAAAJSRORK
AAAAAJSRPPL
AAAAAJSRPQK
AAAAAJSRQNM
AAAAAJSRQOL
AAAAAJSRQPK
AAAAAJSRRMM
AAAAAJSRRNL
AAAAAJSRROK
AAAAAKNRSRK
AAAAAKNSRRK
AAAAAKOQSRK
AAAAAKORRRK
AAAAAKORSPL
AAAAAKORSQK
AAAAAKOSQQL
AAAAAKOSQRK
AAAAAKOSROM
AAAAAKOSRPL
AAAAAKOSRQK
AAAAAKPPSRK
AAAAAKPQRRK
AAAAAKPQSPL
AAAAAKPQSQK
AAAAAKPRPSK
AAAAAKPRQQL
AAAAAKPRQRK
AAAAAKPRRPL
AAAAAKPRRQK
AAAAAKPRSNM
AAAAAKPRSOL
AAAAAKPRSPK
AAAAAKPSPQL
AAAAAKPSPRK
AAAAAKPSQOM
AAAAAKPSQPL
AAAAAKPSQQK
AAAAAKPSRNM
AAAAAKPSROL
AAAAAKQOSRK
AAAAAKQPRRK
AAAAAKQPSPL
AAAAAKQPSQK
AAAAAKQQPSK
AAAAAKQQQRK
AAAAAKQQRPL
AAAAAKQQRQK
AAAAAKQQSNM
AAAAAKQQSOL
AAAAAKQROSK
AAAAAKQRPQL
AAAAAKQRPRK
AAAAAKQRQPL
AAAAAKQRRNM
AAAAAKQRROL
AAAAAKQRSMM
AAAAAKQRSNL
AAAAAKQSORK
AAAAAKQSPPL
AAAAAKQSQNM
AAAAAKQSQOL
AAAAAKQSRMM
AAAAAKQSRNL
AAAAAKRORRK
AAAAAKRPQRK
AAAAAKRPRPL
AAAAAKRPSOL
AAAAAKRQQPL
AAAAAKRQROL
AAAAAKRQSNL
AAAAAKRRQOL
AAAAAKRRRNL
AAAAAKRRSML
AAAAALNRSPL
AAAAALNSRPL
AAAAALORRPL
AAAAALORSOL
AAAAALOSQPL
AAAABFRRSRK
AAAABFRSRRK
AAAABFSRRQL
AAAABFSRRRK
AAAABGQRSRK
AAAABGQSRRK
AAAABGRQSRK
AAAABGRRRRK
AAAABGRRRSJ
AAAABGRRSPL
AAAABGRRSQK
AAAABGRRSRJ
AAAABGRSQQL
AAAABGRSQRK
AAAABGRSROM
AAAABGRSRPL
AAAABGRSRQK
AAAABGRSRRJ
AAAABGSQRQL
AAAABGSQRRK
AAAABGSRQQL
AAAABGSRQRK
AAAABGSRROM
AAAABGSRRPL
AAAABGSRRQK
AAAABGSRRRJ
AAAABHPRSRK
AAAABHPSRRK
AAAABHQQSRK
AAAABHQRRRK
AAAABHQRRSJ
AAAABHQRSPL
AAAABHQRSQK
AAAABHQRSRJ
AAAABHQSQQL
AAAABHQSQRK
AAAABHQSROM
AAAABHQSRPL
AAAABHQSRQK
AAAABHQSRRJ
AAAABHRPSRK
AAAABHRQRRK
AAAABHRQRSJ
AAAABHRQSPL
AAAABHRQSQK
AAAABHRQSRJ
AAAABHRRPSK
AAAABHRRQQL
AAAABHRRQRK
AAAABHRRQSJ
AAAABHRRRPL
AAAABHRRRQK
AAAABHRRRRJ
AAAABHRRRSI
AAAABHRRSNM
AAAABHRRSOL
AAAABHRRSPK
AAAABHRRSQJ
AAAABHRRSRI
AAAABHRSPQL
AAAABHRSPRK
AAAABHRSQOM
AAAABHRSQPL
AAAABHRSQQK
AAAABHRSQRJ
AAAABHRSRNM
AAAABHRSROL
AAAABHRSRPK
AAAABHRSRQJ
AAAABHRSRRI
AAAABHSPRRK
AAAABHSQQQL
AAAABHSQQRK
AAAABHSQRPL
AAAABHSQRQK
AAAABHSQRRJ
AAAABHSRPQL
AAAABHSRPRK
AAAABHSRQPL
AAAABHSRQQK
AAAABHSRQRJ
AAAABHSRRNM
AAAABHSRROL
AAAABHSRRPK
AAAABHSRRQJ
AAAABHSRRRI
AAAABIOSRRK
AAAABIPRRRK
AAAABIPRRSJ
AAAABIPRSPL
AAAABIPRSQK
AAAABIPRSRJ
AAAABIPSQRK
AAAABIPSRPL
AAAABIPSRQK
AAAABIPSRRJ
AAAABIQQRRK
AAAABIQQRSJ
AAAABIQQSPL
AAAABIQQSQK
AAAABIQQSRJ
AAAABIQRQRK
AAAABIQRQSJ
AAAABIQRRPL
AAAABIQRRQK
AAAABIQRRRJ
AAAABIQRRSI
AAAABIQRSNM
AAAABIQRSOL
AAAABIQRSPK
AAAABIQRSQJ
AAAABIQRSRI
AAAABIQSPQL
AAAABIQSPRK
AAAABIQSQPL
AAAABIQSQQK
AAAABIQSQRJ
AAAABIQSRNM
AAAABIQSROL
AAAABIQSRPK
AAAABIQSRQJ
AAAABIQSRRI
AAAABIRPRRK
AAAABIRPRSJ
AAAABIRPSQK
AAAABIRPSRJ
AAAABIRQQRK
AAAABIRQQSJ
AAAABIRQRPL
AAAABIRQRQK
AAAABIRQRRJ
AAAABIRQRSI
AAAABIRQSOL
AAAABIRQSPK
AAAABIRQSQJ
AAAABIRQSRI
AAAABIRRPRK
AAAABIRRPSJ
AAAABIRRQPL
AAAABIRRQQK
AAAABIRRQRJ
AAAABIRRQSI
AAAABIRRROL
AAAABIRRRPK
AAAABIRRRQJ
AAAABIRRRRI
AAAABIRRRSH
AAAABIRRSMM
AAAABIRRSNL
AAAABIRRSOK
AAAABIRRSPJ
AAAABIRRSQI
AAAABIRRSRH
AAAABIRSORK
AAAABIRSPPL
AAAABIRSPQK
AAAABIRSPRJ
AAAABIRSQOL
AAAABIRSQPK
AAAABIRSQQJ
AAAABIRSQRI
AAAABIRSRMM
AAAABIRSRNL
AAAABIRSROK
AAAABIRSRPJ
AAAABIRSRQI
AAAABIRSRRH
AAAABISPRQK
AAAABISPRRJ
AAAABISQPRK
AAAABISQQQK
AAAABISQQRJ
AAAABISQROL
AAAABISQRPK
AAAABISQRQJ
AAAABISQRRI
AAAABISRPQK
AAAABISRPRJ
AAAABISRQOL
AAAABISRQPK
AAAABISRQQJ
AAAABISRQRI
AAAABISRRNL
AAAABISRROK
AAAABISRRPJ
AAAABISRRQI
AAAABISRRRH
AAAABJORRSJ
AAAABJORSQK
AAAABJORSRJ
AAAABJOSQRK
AAAABJOSRPL
AAAABJOSRQK
AAAABJOSRRJ
AAAABJPQRSJ
AAAABJPQSQK
AAAABJPQSRJ
AAAABJPRQRK
AAAABJPRQSJ
AAAABJPRRQK
AAAABJPRRRJ
AAAABJPRRSI
AAAABJPRSOL
AAAABJPRSPK
AAAABJPRSQJ
AAAABJPRSRI
AAAABJPSPRK
AAAABJPSQPL
AAAABJPSQQK
AAAABJPSQRJ
AAAABJPSROL
AAAABJPSRPK
AAAABJPSRQJ
AAAABJPSRRI
AAAABJQPRSJ
AAAABJQPSQK
AAAABJQPSRJ
AAAABJQQQSJ
AAAABJQQRQK
AAAABJQQRRJ
AAAABJQQRSI
AAAABJQQSOL
AAAABJQQSPK
AAAABJQQSQJ
AAAABJQQSRI
AAAABJQRPSJ
AAAABJQRQQK
AAAABJQRQRJ
AAAABJQRQSI
AAAABJQRROL
AAAABJQRRPK
AAAABJQRRQJ
AAAABJQRRRI
AAAABJQRRSH
AAAABJQRSNL
AAAABJQRSOK
AAAABJQRSPJ
AAAABJQRSQI
AAAABJQRSRH
AAAABJQSPQK
AAAABJQSPRJ
AAAABJQSQPK
AAAABJQSQQJ
AAAABJQSQRI
AAAABJQSRNL
AAAABJQSROK
AAAABJQSRPJ
AAAABJQSRQI
AAAABJQSRRH
AAAABJROSRJ
AAAABJRPQSJ
AAAABJRPRRJ
AAAABJRPRSI
AAAABJRPSPK
AAAABJRPSQJ
AAAABJRPSRI
AAAABJRQPSJ
AAAABJRQQRJ
AAAABJRQQSI
AAAABJRQRPK
AAAABJRQRQJ
AAAABJRQRRI
AAAABJRQRSH
AAAABJRQSOK
AAAABJRQSPJ
AAAABJRQSQI
AAAABJRQSRH
AAAABJRRPRJ
AAAABJRRPSI
AAAABJRRQQJ
AAAABJRRQRI
AAAABJRRQSH
AAAABJRRRPJ
AAAABJRRRQI
AAAABJRRRRH
AAAABJRRRSG
AAAABJRRSOJ
AAAABJRRSPI
AAAABJRRSQH
AAAABJRRSRG
AAAABJRSPRI
AAAABJRSQQI
AAAABJRSQRH
AAAABJRSRPI
AAAABJRSRQH
AAAABJRSRRG
AAAABJSPRRI
AAAABJSQRRH
AAAABKNRRSJ
AAAABKNRSQK
AAAABKNRSRJ
AAAABKNSRQK
AAAABKNSRRJ
AAAABKOQRSJ
AAAABKOQSRJ
AAAABKORQSJ
AAAABKORRQK
AAAABKORRRJ
AAAABKORRSI
AAAABKORSPK
AAAABKORSQJ
AAAABKORSRI
AAAABKOSQQK
AAAABKOSQRJ
AAAABKOSRPK
AAAABKOSRQJ
AAAABKOSRRI
AAAABKPPSRJ
AAAABKPQRRJ
AAAABKPQRSI
AAAABKPQSPK
AAAABKPQSQJ
AAAABKPQSRI
AAAABKPRQRJ
AAAABKPRQSI
AAAABKPRRQJ
AAAABKPRRRI
AAAABKPRRSH
AAAABKPRSOK
AAAABKPRSPJ
AAAABKPRSQI
AAAABKPRSRH
AAAABKPSQQJ
AAAABKPSQRI
AAAABKPSRPJ
AAAABKPSRQI
AAAABKPSRRH
AAAABKQPRSI
AAAABKQPSQJ
AAAABKQPSRI
AAAABKQQQSI
AAAABKQQRRI
AAAABKQQRSH
AAAABKQQSQI
AAAABKQQSRH
AAAABKQRQSH
AAAABKQRRRH
AAAABKQRRSG
AAAABLMRSRJ
AAAABLMSRRJ
AAAABLNRRSI
AAAABLNRSQJ
AAAABLNRSRI
AAAABLNSRQJ
AAAABLNSRRI
AAAABLOQRSI
AAAABLOQSRI
AAAABLORRRI
AAAABLORRSH
AAAABLORSQI
AAAABLORSRH
AAAACESRRRK
AAAACFRRRRK
AAAACFRRRSJ
AAAACFRRSQK
AAAACFRRSRJ
AAAACFRSQRK
AAAACFRSRPL
AAAACFRSRQK
AAAACFRSRRJ
AAAACFSRQRK
AAAACFSRRPL
AAAACFSRRQK
AAAACFSRRRJ
AAAACGQRRSJ
AAAACGQRSQK
AAAACGQRSRJ
AAAACGQSQRK
AAAACGQSRPL
AAAACGQSRQK
AAAACGQSRRJ
AAAACGRQRSJ
AAAACGRQSQK
AAAACGRQSRJ
AAAACGRRQRK
AAAACGRRQSJ
AAAACGRRRQK
AAAACGRRRRJ
AAAACGRRRSI
AAAACGRRSOL
AAAACGRRSPK
AAAACGRRSQJ
AAAACGRRSRI
AAAACGRSPRK
AAAACGRSQPL
AAAACGRSQQK
AAAACGRSQRJ
AAAACGRSROL
AAAACGRSRPK
AAAACGRSRQJ
AAAACGRSRRI
AAAACGSQRQK
AAAACGSQRRJ
AAAACGSRQQK
AAAACGSRQRJ
AAAACGSRROL
AAAACGSRRPK
AAAACGSRRQJ
AAAACGSRRRI
AAAACHPRRSJ
AAAACHPRSQK
AAAACHPRSRJ
AAAACHPSRQK
AAAACHPSRRJ
AAAACHQQRSJ
AAAACHQQSQK
AAAACHQQSRJ
AAAACHQRQSJ
AAAACHQRRQK
AAAACHQRRRJ
AAAACHQRRSI
AAAACHQRSOL
AAAACHQRSPK
AAAACHQRSQJ
AAAACHQRSRI
AAAACHQSQQK
AAAACHQSQRJ
AAAACHQSROL
AAAACHQSRPK
AAAACHQSRQJ
AAAACHQSRRI
AAAACHRPSRJ
AAAACHRQQSJ
AAAACHRQRQK
AAAACHRQRRJ
AAAACHRQRSI
AAAACHRQSPK
AAAACHRQSQJ
AAAACHRQSRI
AAAACHRRPSJ
AAAACHRRQQK
AAAACHRRQRJ
AAAACHRRQSI
AAAACHRRRPK
AAAACHRRRQJ
AAAACHRRRRI
AAAACHRRRSH
AAAACHRRSNL
AAAACHRRSOK
AAAACHRRSPJ
AAAACHRRSQI
AAAACHRRSRH
AAAACHRSPRJ
AAAACHRSQPK
AAAACHRSQQJ
AAAACHRSQRI
AAAACHRSROK
AAAACHRSRPJ
AAAACHRSRQI
AAAACHRSRRH
AAAACHSPRRJ
AAAACHSQQRJ
AAAACHSQRQJ
AAAACHSQRRI
AAAACHSRQQJ
AAAACHSRQRI
AAAACHSRRPJ
AAAACHSRRQI
AAAACHSRRRH
AAAACIORSRJ
AAAACIOSRQK
AAAACIOSRRJ
AAAACIPQSRJ
AAAACIPRRRJ
AAAACIPRRSI
AAAACIPRSPK
AAAACIPRSQJ
AAAACIPRSRI
AAAACIPSQRJ
AAAACIPSRPK
AAAACIPSRQJ
AAAACIPSRRI
AAAACIQPSRJ
AAAACIQQRRJ
AAAACIQQRSI
AAAACIQQSQJ
AAAACIQQSRI
AAAACIQRQRJ
AAAACIQRQSI
AAAACIQRRQJ
AAAACIQRRRI
AAAACIQRRSH
AAAACIQRSOK
AAAACIQRSPJ
AAAACIQRSQI
AAAACIQRSRH
AAAACIQSQQJ
AAAACIQSQRI
AAAACIQSRPJ
AAAACIQSRQI
AAAACIQSRRH
AAAACIRPRSI
AAAACIRPSRI
AAAACIRQRRI
AAAACIRQRSH
AAAACIRQSQI
AAAACIRQSRH
AAAACIRRQSH
AAAACIRRRRH
AAAACIRRRSG
AAAACIRRSQH
AAAACIRRSRG
AAAACJNRSRJ
AAAACJNSRRJ
AAAACJORRSI
AAAACJORSQJ
AAAACJORSRI
AAAACJOSRQJ
AAAACJOSRRI
AAAACJPQSRI
AAAACJPRRRI
AAAACJPRRSH
AAAACJPRSQI
AAAACJPRSRH
AAAACJPSRRH
AAAACKNRSRI
AAAADERRSRJ
AAAADERSRQK
AAAADERSRRJ
AAAADESRRQK
AAAADESRRRJ
AAAADFQRSRJ
AAAADFQSRRJ
AAAADFRQSRJ
AAAADFRRRRJ
AAAADFRRRSI
AAAADFRRSPK
AAAADFRRSQJ
AAAADFRRSRI
AAAADFRSQRJ
AAAADFRSRPK
AAAADFRSRQJ
AAAADFRSRRI
AAAADFSQRRJ
AAAADFSRQRJ
AAAADFSRRQJ
AAAADFSRRRI
AAAADGPRSRJ
AAAADGPSRRJ
AAAADGQRRRJ
AAAADGQRRSI
AAAADGQRSQJ
AAAADGQRSRI
AAAADGQSQRJ
AAAADGQSRQJ
AAAADGQSRRI
AAAADGRQRSI
AAAADGRQSQJ
AAAADGRQSRI
AAAADGRRQSI
AAAADGRRRQJ
AAAADGRRRRI
AAAADGRRRSH
AAAADGRRSPJ
AAAADGRRSQI
AAAADGRRSRH
AAAADGRSQRI
AAAADGRSRPJ
AAAADGRSRQI
AAAADGRSRRH
AAAADHPRRSI
AAAADHPRSQJ
AAAADHPRSRI
AAAADHPSRRI
AAAADHQQSRI
AAAADHQRRSH
AAAADHQRSQI
AAAADHQRSRH
AAAADHQSRRH
AAAAEERRRSI
AAAAEERRSRI
AAAAEERSRRI
AAAAEESRRRI
AAAAEFQRSRI
AAAAEFQSRRI
AAAAEFRRSRH
AAABAGRRRSJ
AAABAGRRSQK
AAABAGRRSRJ
AAABAGRSQRK
AAABAGRSRQK
AAABAGRSRRJ
AAABAGSRQRK
AAABAGSRRQK
AAABAGSRRRJ
AAABAHQRRSJ
AAABAHQRSQK
AAABAHQRSRJ
AAABAHQSRQK
AAABAHQSRRJ
AAABAHRQRSJ
AAABAHRQSQK
AAABAHRQSRJ
AAABAHRRQSJ
AAABAHRRRQK
AAABAHRRRRJ
AAABAHRRRSI
AAABAHRRSOL
AAABAHRRSPK
AAABAHRRSQJ
AAABAHRRSRI
AAABAHRSPRK
AAABAHRSQQK
AAABAHRSQRJ
AAABAHRSROL
AAABAHRSRPK
AAABAHRSRQJ
AAABAHRSRRI
AAABAHSQRQK
AAABAHSQRRJ
AAABAHSRQQK
AAABAHSRQRJ
AAABAHSRROL
AAABAHSRRPK
AAABAHSRRQJ
AAABAHSRRRI
AAABAIPRSRJ
AAABAIPSRQK
AAABAIPSRRJ
AAABAIQQSRJ
AAABAIQRQSJ
AAABAIQRRQK
AAABAIQRRRJ
AAABAIQRRSI
AAABAIQRSPK
AAABAIQRSQJ
AAABAIQRSRI
AAABAIQSQQK
AAABAIQSQRJ
AAABAIQSRPK
AAABAIQSRQJ
AAABAIQSRRI
AAABAIRPSRJ
AAABAIRQRRJ
AAABAIRQRSI
AAABAIRQSPK
AAABAIRQSQJ
AAABAIRQSRI
AAABAIRRPSJ
AAABAIRRQRJ
AAABAIRRQSI
AAABAIRRRPK
AAABAIRRRQJ
AAABAIRRRRI
AAABAIRRRSH
AAABAIRRSOK
AAABAIRRSPJ
AAABAIRRSQI
AAABAIRRSRH
AAABAIRSPRJ
AAABAIRSQPK
AAABAIRSQQJ
AAABAIRSQRI
AAABAIRSROK
AAABAIRSRPJ
AAABAIRSRQI
AAABAIRSRRH
AAABAISPRRJ
AAABAISQQRJ
AAABAISQRQJ
AAABAISQRRI
AAABAISRQQJ
AAABAISRQRI
AAABAISRRPJ
AAABAISRRQI
AAABAISRRRH
AAABAJORSRJ
AAABAJOSRRJ
AAABAJPQSRJ
AAABAJPRRRJ
AAABAJPRRSI
AAABAJPRSPK
AAABAJPRSQJ
AAABAJPRSRI
AAABAJPSQRJ
AAABAJPSRPK
AAABAJPSRQJ
AAABAJPSRRI
AAABAJQQRSI
AAABAJQQSQJ
AAABAJQQSRI
AAABAJQRQSI
AAABAJQRRQJ
AAABAJQRRRI
AAABAJQRRSH
AAABAJQRSOK
AAABAJQRSPJ
AAABAJQRSQI
AAABAJQRSRH
AAABAJQSQQJ
AAABAJQSQRI
AAABAJQSRPJ
AAABAJQSRQI
AAABAJQSRRH
AAABAJRPRSI
AAABAJRPSRI
AAABAJRQRRI
AAABAJRQRSH
AAABAJRQSQI
AAABAJRQSRH
AAABAJRRQSH
AAABAJRRRQI
AAABAJRRRRH
AAABAJRRRSG
AAABAJRRSPI
AAABAJRRSQH
AAABAJRRSRG
AAABAKORRSI
AAABAKORSQJ
AAABAKORSRI
AAABAKOSRQJ
AAABAKOSRRI
AAABAKPQSRI
AAABAKPRRRI
AAABAKPRRSH
AAABAKPRSQI
AAABAKPRSRH
AAABAKPSRRH
AAABBFRRSRJ
AAABBFRSRRJ
AAABBFSRRRJ
AAABBGQRSRJ
AAABBGQSRRJ
AAABBGRQSRJ
AAABBGRRRRJ
AAABBGRRRSI
AAABBGRRSPK
AAABBGRRSQJ
AAABBGRRSRI
AAABBGRSQRJ
AAABBGRSRPK
AAABBGRSRQJ
AAABBGRSRRI
AAABBGSQRRJ
AAABBGSRQRJ
AAABBGSRRQJ
AAABBGSRRRI
AAABBHPSRRJ
AAABBHQRRSI
AAABBHQRSQJ
AAABBHQRSRI
AAABBHQSQRJ
AAABBHQSRQJ
AAABBHQSRRI
AAABBHRQRSI
AAABBHRQSQJ
AAABBHRQSRI
AAABBHRRQSI
AAABBHRRRQJ
AAABBHRRRRI
AAABBHRRRSH
AAABBHRRSPJ
AAABBHRRSQI
AAABBHRRSRH
AAABBHRSQRI
AAABBHRSRPJ
AAABBHRSRQI
AAABBHRSRRH
AAABBHSQRRI
AAABBHSRRRH
AAABBIPRRSI
AAABBIPRSRI
AAABBIPSRRI
AAABBIQQSRI
AAABBIQRRRI
AAABBIQRRSH
AAABBIQRSQI
AAABBIQRSRH
AAABBIQSRRH
AAABCFRRRSI
AAABCFRRSRI
AAABCFRSRQJ
AAABCFRSRRI
AAABCFSRRRI
AAABCGQRSRI
AAABCGQSRRI
AAABCGRRRSH
AAABCGRRSRH
AAABCGRSRRH
AAABFRSRRJB
AAABFSRRRJB
AAABGQSRRJB
AAABGRRRRJB
AAABGRRRSHC
AAABGRRRSIB
AAABGRRSPKB
AAABGRRSQIC
AAABGRRSQJB
AAABGRRSRHC
AAABGRRSRIB
AAABGRSQRJB
AAABGRSRPKB
AAABGRSRQIC
AAABGRSRQJB
AAABGRSRRGD
AAABGRSRRHC
AAABGRSRRIB
AAABGSQRRJB
AAABGSRQRJB
AAABGSRRPKB
AAABGSRRQIC
AAABGSRRQJB
AAABGSRRRGD
AAABGSRRRHC
AAABGSRRRIB
AAABHQRRSIB
AAABHQRSQJB
AAABHQRSRHC
AAABHQRSRIB
AAABHQSQRJB
AAABHQSRPKB
AAABHQSRQIC
AAABHQSRQJB
AAABHQSRRHC
AAABHQSRRIB
AAABHRQRSIB
AAABHRQSQJB
AAABHRQSRHC
AAABHRQSRIB
AAABHRRQRJB
AAABHRRQSIB
AAABHRRRPKB
AAABHRRRQJB
AAABHRRRRHC
AAABHRRRRIB
AAABHRRRSFD
AAABHRRRSGC
AAABHRRRSHB
AAABHRRSOKB
AAABHRRSPIC
AAABHRRSPJB
AAABHRRSQGD
AAABHRRSQHC
AAABHRRSQIB
AAABHRRSRFD
AAABHRRSRGC
AAABHRRSRHB
AAABHRSPRJB
AAABHRSQPKB
AAABHRSQQIC
AAABHRSQQJB
AAABHRSQRHC
AAABHRSQRIB
AAABHRSROKB
AAABHRSRPIC
AAABHRSRPJB
AAABHRSRQGD
AAABHRSRQHC
AAABHRSRQIB
AAABHRSRRFD
AAABHRSRRGC
AAABHSQRQJB
AAABHSQRRHC
AAABHSQRRIB
AAABHSRPRJB
AAABHSRQQJB
AAABHSRQRHC
AAABHSRQRIB
AAABHSRROKB
AAABHSRRPIC
AAABHSRRPJB
AAABHSRRQHC
AAABHSRRQIB
AAABHSRRRFD
AAABHSRRRGC
AAABIPRRSIB
AAABIPRSQJB
AAABIPRSRHC
AAABIPRSRIB
AAABIPSRQJB
AAABIPSRRHC
AAABIPSRRIB
AAABIQQRSIB
AAABIQQSQJB
AAABIQQSRIB
AAABIQRQSIB
AAABIQRRQJB
AAABIQRRRHC
AAABIQRRRIB
AAABIQRRSGC
AAABIQRSOKB
AAABIQRSPIC
AAABIQRSPJB
AAABIQRSQHC
AAABIQRSQIB
AAABIQRSRFD
AAABIQRSRGC
AAABIQSQQJB
AAABIQSQRHC
AAABIQSQRIB
AAABIQSROKB
AAABIQSRPIC
AAABIQSRPJB
AAABIQSRQHC
AAABIQSRRFD
AAABIQSRRGC
AAABIRPRSIB
AAABIRPSRIB
AAABIRQQSIB
AAABIRQRQJB
AAABIRQRRIB
AAABIRQRSGC
AAABIRQSPJB
AAABIRQSQHC
AAABIRQSRGC
AAABIRRPSIB
AAABIRRQQJB
AAABIRRQSGC
AAABIRRRPJB
AAABIRRRQHC
AAABIRRRRGC
AAABIRRRSFC
AAABIRRSNKB
AAABIRRSOJB
AAABIRRSPHC
AAABIRRSQGC
AAABIRRSRED
AAABIRRSRFC
AAABIRSPQJB
AAABIRSQPJB
AAABIRSQQHC
AAABIRSQRGC
AAABIRSRNKB
AAABIRSROJB
AAABIRSRPHC
AAABIRSRQGC
AAABIRSRRFC
AAABISRRRFC
AAABJOSRQJB
AAABJPRRSGC
AAABJPRSPJB
AAABJPRSQHC
AAABJPRSRGC
AAABJPSRQHC
AAABJPSRRGC
AAABJQQSRGC
AAABJQRRSFC
AAABJQRSQGC
AAABJQRSRFC
AAABJQSRRFC
AAACAGRRSRI
AAACAGRSRRI
AAACAGSRRRI
AAACAHQSRRI
AAACAHRRRSH
AAACAHRRSRH
AAACAHRSRRH
AAACFRSRRHC
AAACFSRRRHC
AAACGRRRSGC
AAACGRRSQHC
AAACGRRSRGC
AAACGRSRQHC
AAAQRHBBISR
AAAQSHBBIRR
AAARRHBBHRS
AAARRHBBHSR
AAARRIBBGSR
AABAAGRRSRJ
AABAAGRSRRJ
AABAAGSRRRJ
AABAAHQRSRJ
AABAAHQSRRJ
AABAAHRQSRJ
AABAAHRRRRJ
AABAAHRRRSI
AABAAHRRSPK
AABAAHRRSQJ
AABAAHRRSRI
AABAAHRSQRJ
AABAAHRSRPK
AABAAHRSRQJ
AABAAHRSRRI
AABAAHSQRRJ
AABAAHSRQRJ
AABAAHSRRPK
AABAAHSRRQJ
AABAAHSRRRI
AABAAIPSRRJ
AABAAIQRRRJ
AABAAIQRRSI
AABAAIQRSQJ
AABAAIQRSRI
AABAAIQSQRJ
AABAAIQSRPK
AABAAIQSRQJ
AABAAIQSRRI
AABAAIRQRSI
AABAAIRQSQJ
AABAAIRQSRI
AABAAIRRQRJ
AABAAIRRQSI
AABAAIRRRQJ
AABAAIRRRRI
AABAAIRRSOK
AABAAIRRSPJ
AABAAIRSPRJ
AABAAIRSQQJ
AABAAIRSROK
AABAAIRSRPJ
AABAAISQRQJ
AABAAISRQQJ
AABAAISRRPJ
AABAAJPRSQJ
AABAAJPSRQJ
AABABGRRRSI
AABABGRRSQJ
AABABGRRSRI
AABABGRSRQJ
AABABGRSRRI
AABABGSRRQJ
AABABGSRRRI
AABABHQRSRI
AABABHQSRRI
AABABHRQSRI
AABABHRRRRI
AABABHRRRSH
AABABHRRSPJ
AABABHRRSQI
AABABHRRSRH
AABABHRSQRI
AABABHRSRQI
AABABHRSRRH
AABABHSRRRH
AABABIPRSRI
AABABIPSRRI
AABABIQRRSH
AABABIQRSQI
AABABIQRSRH
AABABIQSRRH
AABACFRSRRI
AABACGRRSRH
AABACGRSRRH
AABAGRRSRIB
AABAGRSRQJB
AABAGRSRRIB
AABAGSRRRIB
AABAHQRSRIB
AABAHQSRRIB
AABAHRQSRIB
AABAHRRRRIB
AABAHRRRSGC
AABAHRRRSHB
AABAHRRSPJB
AABAHRRSQHC
AABAHRRSQIB
AABAHRRSRGC
AABAHRRSRHB
AABAHRSQRIB
AABAHRSRPJB
AABAHRSRQHC
AABAHRSRQIB
AABAHRSRRGC
AABAHRSRRHB
AABAHSQRRIB
AABAHSRQRIB
AABAHSRRPJB
AABAHSRRQIB
AABAHSRRRGC
AABAHSRRRHB
AABAIPSRRIB
AABAIQRRSHB
AABAIQRSQIB
AABAIQRSRGC
AABAIQRSRHB
AABAIQSQRIB
AABAIQSRQIB
AABAIQSRRGC
AABAIQSRRHB
AABAIRQRSHB
AABAIRQSQIB
AABAIRQSRHB
AABAIRRQSHB
AABAIRRRQIB
AABAIRRRRHB
AABAIRRRSFC
AABAIRRRSGB
AABAIRRSPIB
AABAIRRSQHB
AABAIRRSRFC
AABAIRRSRGB
AABAIRSQQIB
AABAIRSQRHB
AABAIRSRPIB
AABAIRSRQHB
AABAIRSRRFC
AABAIRSRRGB
AABAISQRRHB
AABAISRRRGB
AABAJPRRSHB
AABAJPRSRHB
AABAJPSRRHB
AABAJQQSRHB
AABAJQRRSGB
AABAJQRSQHB
AABAJQRSRGB
AABAJQSRRGB
AABBAHRRSRH
AABBAHRSRRH
AABBGRRRSHB
AABBGRRSQIB
AABBGRRSRHB
AABBGRSRQIB
AABBGRSRRHB
AABBGSRRRHB
AABBHQRSRHB
AABBHQSRRHB
AABBHRRRSGB
AABBHRRSQHB
AABBHRRSRGB
AABBHRSRRGB
AAGRRBBBRSH
AAGSRBBBRRH
""".split()
RAISED_SINGLE=['AAAAAIQQSQL', 'AAAAAIQSQPM', 'AAAAAIQSQQL', 'AAAAAISQQQL', 'AAAAAJPSQQL', 'AAAAAJQQQSK', 'AAAAAJQQRQL', 'AAAAAJQQSOM', 'AAAAAJQQSPL', 'AAAAAJQQSQK', 'AAAAAJQRQQL', 'AAAAAJQSPPM', 'AAAAAJQSPQL', 'AAAAAJQSQOM', 'AAAAAJQSQPL', 'AAAAAJQSQQK', 'AAAAAJRQQQL', 'AAAAAJSPQQL', 'AAAAAJSQPQL', 'AAAAAJSQQPL', 'AAAAAJSQQQK', 'AAAAAKOSQQL', 'AAAAAKPQSPL', 'AAAAAKPQSQK', 'AAAAAKPRQQL', 'AAAAAKPSPQL', 'AAAAAKPSQOM', 'AAAAAKPSQPL', 'AAAAAKPSQQK', 'AAAAAKQPSPL', 'AAAAAKQPSQK', 'AAAAAKQQPSK', 'AAAAAKQQQRK', 'AAAAAKQQRPL', 'AAAAAKQQRQK', 'AAAAAKQQSNM', 'AAAAAKQQSOL', 'AAAAAKQRPQL', 'AAAAAKQRQPL', 'AAAAAKQSPPL', 'AAAAAKQSQNM', 'AAAAAKQSQOL', 'AAAAAKRQQPL', 'AAAAALOSQPL', 'AAAABHQSQQL', 'AAAABHSQQQL', 'AAAABIQQSPL', 'AAAABIQQSQK', 'AAAABIQSPQL', 'AAAABIQSQPL', 'AAAABIQSQQK', 'AAAABISQQQK', 'AAAABJPQSQK', 'AAAABJPSQPL', 'AAAABJPSQQK', 'AAAABJQPSQK', 'AAAABJQQQSJ', 'AAAABJQQRQK', 'AAAABJQQSOL', 'AAAABJQQSPK', 'AAAABJQQSQJ', 'AAAABJQRQQK', 'AAAABJQSPQK', 'AAAABJQSQPK', 'AAAABJQSQQJ', 'AAAABKOSQQK', 'AAAABKPQSPK', 'AAAABKPQSQJ', 'AAAABKPSQQJ', 'AAAABKQPSQJ', 'AAAABKQQQSI', 'AAAABKQQSQI', 'AAAACHQQSQK', 'AAAACHQSQQK', 'AAAACIQQSQJ', 'AAAACIQSQQJ', 'AAABAIQSQQK', 'AAABAJQQSQJ', 'AAABAJQSQQJ', 'AAABIQQSQJB', 'AAABIQSQQJB']

def four_layer_flags(weight, goal, triples=0):
    g=space(11,3)
    for core in CORES[4:]:
        free=g.full^sum(g.bit[x] for x in core)
        layer=g.layers(g.seed(core),(),(free,)*weight)[-1]
        cohorts=tuple(orbits(g,core,layer)) if core==FRAME else ((121,0),)
        for x,orbit in cohorts:
            yield core,x,layer^g.bit[x],weight,goal,triples
            layer &= ~orbit


def limited_moment(q,available,cap):
    """Keep counts of marked fours, further triples and further double-or-heavier sites."""
    states={(0,0):1}
    truncation=(1<<(cap+1))-1
    for i,m in enumerate(q):
        choices=({sheet_data(m)[j][2] for j in available[i]} if i in available
                 else raised_profiles(m))
        following={}
        for (f,c),old in states.items():
            for a,b,d,s in choices:
                if f+a<=4 and c+b<=6:
                    key=(f+a,c+b)
                    following[key]=following.get(key,0) | ((old<<(b+d))&truncation)
        states={key:val for key,val in following.items() if val}
    return max((sum(q)+48+4*c+2*(mask.bit_length()-1)
                for (f,c),mask in states.items() if f==4),default=0)


def smaller_pair_cap(n,cap):
    sheets=sheet_data(18)
    good=[i for i in range(len(sheets)) if raised_sumsets(18,i) is not None]
    for pos,i in enumerate(good):
        a,c,d,s=sheets[i][2]
        for j in good[pos:]:
            b,e,h,t=sheets[j][2]
            if a+b>4 or c+e>6 or c+e+d+h>cap:
                continue
            limit=coarse_slabs(raised_sumsets(18,i),raised_sumsets(18,j),
                               4-a-b,10-a-b-c-e)
            check(limit<n-36,"two lifted 18-slices at the strengthened threshold")
@lru_cache(None)
def other_heights(q,cap):
    possibilities={(0,0,0)}
    for mass in q[2:10]:
        local={(a,c,c+d) for a,c,d,s in raised_profiles(mass)}
        possibilities={(f+a,t+c,b+d) for f,t,b in possibilities
                       for a,c,d in local if f+a<=4 and t+c<=6 and b+d<=cap}
    return tuple(possibilities)


@lru_cache(131072)
def tail_energy(q,cap,f,c,doubles):
    return max((sum(q)+48+4*(c+t)+2*(doubles+b) for a,t,b in other_heights(q,cap)
                if f+a==4 and c+t<=6 and doubles+b<=cap),default=0)


@lru_cache(None)
def opposite_histograms(q,base,cap):
    fits={}
    for upper in raised_profiles(q[1]):
        roots={}
        for lower in raised_profiles(q[10]):
            f,c,d,s=map(sum,zip(base,upper,lower))
            if f>4 or c>6 or c+d>cap:
                continue
            energy=tail_energy(q,cap,f,c,c+d)
            if word_fails_price(q,energy):
                root=next(w for v,w in zip(lower,(4,3,2,1)) if v)
                roots.setdefault(root,[]).append(tuple(sum(lower[:end]) for end in (4,3,2,1)))
        if roots:
            fits[upper]=roots
    return fits



def minimal_costs(costs):
    minima=[]
    for a,b,c in sorted(set(costs)):
        if not any(x<=a and y<=b and z<=c for x,y,z in minima):
            minima.append((a,b,c))
    return tuple(minima)


@lru_cache(None)
def geometric_cost_groups(n):
    groups={}
    for _,_,h,holes,lines in sheet_data(n):
        a,c,d,s=h
        groups.setdefault((holes,lines),set()).add((a,a+c,a+c+d))
    return tuple((holes,lines,minimal_costs(group)) for (holes,lines),group in groups.items())


@lru_cache(None)
def rich_costs(n,demands):
    return minimal_costs(t for H,L,group in geometric_cost_groups(n)
                         if all(all(u<=h or v<=ell for u,v in row)
                                for h,ell,row in zip(H,L,demands)) for t in group)


def single_anchor_resources(q):
    costs=((0,0,0),)
    for i,n in enumerate(q):
        if n<17:
            continue
        demands=tuple(tuple(row) for row in load_requirements(q[i:]+q[:i]))
        allowed=rich_costs(n,demands)
        costs=minimal_costs((a+x,b+y,c+z) for a,b,c in costs for x,y,z in allowed)
        if not costs:
            break
    return costs


def two_light_sheets_at_85():
    shapes=plane_shapes_18()
    g=space(11,2)
    rows=[g.sequence(s) for s in shapes]
    for i,first in enumerate(shapes):
        for j,second in enumerate(shapes[:i+1]):
            f=9-sum(w==4 for x,w in first+second)
            t=11-sum(w>=3 for x,w in first+second)
            if min(f,t)>=0 and coarse_slabs(rows[i],rows[j],f,t)>=49:
                yield ("single-slab",(first,((j,f,t,49),)))


@lru_cache(None)
def line_support_upper(mask):
    size=pop(mask)
    if size<5:
        return size
    return min(sum(min(4,pop(line&mask)) for line in pencil) for pencil in plane_lines())


@lru_cache(None)
def support_pair_possible(holes,u,w):
    """Normalize one of the minus-side sites at zero, then choose u plus-side sites."""
    if u>w:
        return support_pair_possible(holes,w,u)
    if not u:
        return True
    if line_support_upper(holes)<w:
        return False
    # On larger masks leave the pair unrestricted beyond the first upper bound.
    if u==1 or pop(holes)>25:
        return True
    g=space(11,2)
    translates={x:g.shift(holes,g.mul[10][x]) for x in bits(holes)}
    def visit(pool,minus,need):
        if pop(minus)<w or line_support_upper(minus)<w:
            return False
        if not need:
            return True
        while pop(pool)>=need:
            bit=pool&-pool
            pool^=bit
            if visit(pool,minus&translates[bit.bit_length()-1],need-1):
                return True
        return False
    return visit(holes,g.full,u)


@lru_cache(None)
def one_marked_base(n,idx):
    g=space(11,2)
    S,A,_,_,_=sheet_data(n)[idx]
    variants={(1,g.full^A[9])}
    for x,w in S:
        if w==4:
            actual=g.sequence(tuple((y,10 if y==x else m) for y,m in S))
            if actual is not None:
                variants.add((0,g.full^actual[9]))
    return tuple(variants)


@lru_cache(None)
def resources_by_support(shapes):
    groups={}
    for a,c,d,s in shapes:
        groups.setdefault(a+c+d+s,[]).append((a,a+c,a+c+d))
    return tuple((m,minimal_costs(costs)) for m,costs in groups.items())


def combine_resources(left,right):
    return minimal_costs((a+x,b+y,c+z) for a,b,c in left for x,y,z in right
                         if a+x<=9 and b+y<=11 and c+z<=28)


def paired_single_anchor_resources(q):
    charts=admissible_charts(q)
    if any(not group for group in charts.values()):
        return ()
    if not charts:
        return ((0,0,0),)
    hist={i:tuple(sorted({sheet_data(q[i])[j][2] for j in group})) for i,group in charts.items()}
    base=min(charts,key=lambda i:(len(charts[i]),-q[i]))
    delta=max(range(1,11),key=lambda d:(min(q[(base+d)%11],q[(base-d)%11]),q[(base+d)%11]))
    hi,lo=(base+delta)%11,(base-delta)%11
    if not q[lo]:
        return single_anchor_resources(q)
    other=((0,0,0),)
    for i in charts:
        if i not in (base,hi,lo):
            other=combine_resources(other,[(a,a+c,a+c+d) for a,c,d,s in hist[i]])
    upper=hist[hi] if hi in hist else planar_profiles(q[hi])
    lower=hist[lo] if lo in hist else planar_profiles(q[lo])
    pairs={}
    for u,U in resources_by_support(tuple(upper)):
        for w,W in resources_by_support(tuple(lower)):
            key=tuple(sorted((u,w)))
            pairs[key]=minimal_costs(pairs.get(key,())+combine_resources(U,W))
    candidates=set()
    for j in charts[base]:
        a,c,d,_=sheet_data(q[base])[j][2]
        for mark_elsewhere,holes in one_marked_base(q[base],j):
            allowed=minimal_costs(t for (u,w),K in pairs.items() if support_pair_possible(holes,u,w) for t in K)
            for x,y,z in combine_resources(allowed,other):
                candidates.add((a+max(mark_elsewhere,x),a+c+max(mark_elsewhere,y),
                                a+c+d+max(mark_elsewhere,z)))
    return minimal_costs(candidates)


def verify_normalized_price():
    n=85
    K=1331*179-n*n+1
    B=comb(n,11)
    delta=(n%11)*(11-n%11)
    bound=(K-1)//133
    check(delta==24 and bound==1737 and Fraction(bound,2)<=30**2,"normalized energy split")
    C=cycle_cost(11,Fraction(30),Fraction(bound,2))
    check((delta+1)*K*C<=factorial(11)*B,"low-energy normalized price")
    # Every minimal-energy word consists of seven copies of the full field
    # and eight additional distinct residues. Check all placements directly.
    for extra in combinations(range(11),8):
        q=tuple(7+int(i in extra) for i in range(11))
        D=11*sum(x*x for x in q)-n*n
        H=11*packed_polynomials(n)(tuple(q[i] for i in SECTOR))-B
        check(D==delta and H==70,"minimal-energy trace")
    q=(0,0,0,0,0,9,16,18,16,16,10)
    H=11*direct_scalar(q,11)[11][0]-B
    D=11*sum(x*x for x in q)-n*n
    K=1331*145-n*n+1
    check((H,D,K*H+B*D)==(-788714877309,6778,-1910365596705639),"single-anchor obstruction")
    check((K-133*delta)*H+B*(D-delta)>0,"normalization removes this negative column")
    before=single_anchor_resources(q)
    after=paired_single_anchor_resources(q)
    fits=lambda x:x[0]<=2 and x[1]<=4 and x[2]<=16
    check(any(map(fits,before)) and not any(map(fits,after)),"marked opposite-pair obstruction")


def histogram_summary(resources,delta=0):
    n=85
    B=comb(n,11)
    thresholds=[]
    for q,lower in resources.items():
        if not lower:
            continue
        H=11*packed_polynomials(n)(tuple(q[i] for i in SECTOR))-B
        D=11*sum(a*a for a in q)-n*n
        check(H<0,"negative single-anchor trace")
        cutoff=(B*(D-delta)+(n*n+133*delta-1)*(-H))//(1331*(-H))
        thresholds.extend((cutoff,a,b,c) for a,b,c in lower)
    # Keep only the most permissive requirements of a negative-price column.
    risks=[]
    for row in sorted(set(thresholds)):
        if not any(all(x<=y for x,y in zip(old,row)) for old in risks):
            risks.append(row)
    counts=Counter()
    excluded=Counter()
    for ell,(F,T,U) in enumerate(((8,10,27),(7,9,21),(6,7,17),(0,6,11)),1):
        for a in range(F+1):
            for c in range(T-a+1):
                for d in range(U-a-c+1):
                    s=91-10*ell-4*a-3*c-2*d
                    if s<0:
                        continue
                    counts[ell]+=1
                    if ell!=1:
                        continue
                    f,t,b=a+1,a+c+1,a+c+d+1
                    moment=n+6*f+4*t+2*b
                    if moment<=179 and all(moment<=k or f<x or t<y or b<z for k,x,y,z in risks):
                        excluded[a,c]+=1
    check(counts[1]==1353,"one-anchor histograms")
    check([excluded[0,c] for c in range(3)]==[28,27,26],"one anchor with up to two triples")
    return tuple(counts[i] for i in range(1,5)),sum(excluded.values())


def auxiliary_checks():
    t=ast.parse(Path(__file__).read_bytes())
    check(not any(isinstance(a,ast.Assert) for a in ast.walk(t)),"AST assertion")
    check(not any(isinstance(a,ast.Constant) and isinstance(a.value,(float,complex))
                  for a in ast.walk(t)),"inexact literal")
    check(not any(isinstance(a, ast.Div) for a in ast.walk(t)), "true division")
    std={"ast","collections","concurrent","fractions","functools","itertools","math","pathlib","multiprocessing","os"}
    for a in ast.walk(t):
        if isinstance(a,ast.Import):
            check(all(m.name.split(".")[0] in std for m in a.names),"nonstandard import")
        if isinstance(a,ast.ImportFrom):
            check(a.module.split(".")[0] in std,"nonstandard import")
    print("AST 0/0/0/0, no true division", flush=True)
    directions=normals(11)
    kernels=[{j for j,v in enumerate(directions) if sum(a*b for a,b in zip(u,v))%11==0}
             for u in directions]
    check(len(directions)==133 and all(len(k)==12 for k in kernels),"projective incidence degrees")
    check(all(len(a&b)==1 for a,b in combinations(kernels,2)),"projective incidence Gram matrix")
    check_planar_witnesses()
    check(tuple(len(PLANAR_WITNESSES[i]) for i in range(5))==(52,21,10,5,1),"frontier size")
    lower_witness(11)
    five_four_plane()
    heavy_witnesses()
    plane_nineteen()
    lines=line_orbits()
    check(tuple(max(sum(m for _,m in s) for s in lines if sum(m==10 for _,m in s)==e)
                for e in (0,1,2))==(9,15,20),"line mass ceilings")
    check(tuple(sum(7-i for i in range(j))-16 for j in (3,4))==(2,6),"horizontal rank defects")
    gs=space(11,3)
    base_plane=next(s0 for s0 in PLANAR_WITNESSES[0] if hist_of(s0)==(0,0,0,16))
    data=gs.sequence(base_plane+((121,1),(122,1)))
    floors=[]
    for k in (2,3):
        hs={}
        for e in bits(data[k]):
            x,y,h=gs.coords[e]
            hs.setdefault(h,set()).add((x,y,0))
        rs={(h,j):rank(s0,6-j,11)-comb(7-j,2) for h,s0 in hs.items() for j in range(len(hs))}
        floors.append(max(sum(rs[h,j] for j,h in enumerate(order)) for order in permutations(hs)))
    check(floors==[3,16],"horizontal interpolation in the sample block")
    check(interpolation_example()==((90,37,49),(212,46,62)),"partial sextic example")
    g=space(11,2)
    anchors=((0,10),(1,10),(11,10))
    reps=Counter()
    for x in range(121):
        if g.sequence(anchors+((x,10),)) is not None:
            a,b=g.coords[x]
            rel=(a+b-1,-a,-b,1)
            reps[circuit_key(0,rel)]+=1
    check(sorted(reps.values())==[3,12,12] and
          set(reps)=={circuit_key(0,(i,-i,-1,1)) for i in (1,2,3)},"planar four-anchor classes")
    check([moment_max(91-10*i,FOURS[i],TRIPLES[i]) for i in range(5)]==[267,231,203,173,145],
          "sharp-cap second moment ceilings")
    check(moment_max(51,0,6)==119,"target four-anchor light second moment")
    check(51+2*11+4*6==97 and 51-2*11-6==23,"four-anchor light multiplicities")
    # Match unequal pairs in a line directly, without choosing a greedy matching.
    @lru_cache(None)
    def match(piles):
        best=0
        for i,j in combinations(range(len(piles)),2):
            a=list(piles)
            a[i]-=1
            a[j]-=1
            best=max(best,1+match(tuple(sorted(x for x in a if x))))
        return best
    def partitions(k,m,counts):
        if not k:
            n=sum(counts)
            check(match(counts)==min(n//2,n-max(counts,default=0)),"line matching")
        for j in range(m,min(10,k)+1):
            partitions(k-j,j,counts+(j,))
    for k in range(21):
        partitions(k,1,())
    check(38-20==18 and 51-2*18==15,"coplanar fiber remainder")
    for core in CORES[4:]:
        gs=space(11,3)
        dirs=Counter()
        for a,b in combinations(core,2):
            d=tuple((y-x)%11 for x,y in zip(gs.coords[a],gs.coords[b]))
            u=pow(next(x for x in d if x),-1,11)
            dirs[tuple(x*u%11 for x in d)]+=1
        expected=([1]*6 if core[-1]==121 else [1,1,2,2] if core[-1]==12 else [1,1,1,1,2])
        check(sorted(dirs.values())==expected,"anchor directions")
    m=centered_face()
    check(678<m<680,"centered face moment range")
    return m


def main_worker(job):
    tag,data=job
    if tag=="sector":
        return tag,(data[0][0],spectral_high(*data))
    if tag=="single-slab":
        test_slab(*data)
        return tag,None
    if tag=="raised-geometry":
        return tag,(data,raised_price(data),single_anchor_resources(data),paired_single_anchor_resources(data))
    if tag=="raised-opposite":
        return tag,(data,one_sheet_check(*data,raised=True))
    if tag=="geometry":
        return tag,(data,price_geometry(data))
    if tag=="opposite":
        n,idx,q=data
        reverse=(q[0],)+tuple(reversed(q[1:]))
        if q[1]==q[10] and q[9]<q[2] and not one_sheet_check(n,idx,reverse):
            return tag,(data,False)
        return tag,(data,one_sheet_check(*data))
    if tag=="single":
        single_four(*data)
        return tag,None
    return tag,subproblem(job)


def main():
    face=auxiliary_checks()
    # The three sheet types and the linear group are shared read-only by the forked workers.
    for n in (17,18):
        sheet_data(n)
    images_of_vectors()
    case=FAN_CASES[0]
    # A further double-or-heavier site costs two units above the first moment,
    # a further triple another four, and the four marked fourfolds cost 48.
    hcase=(RAISED_N,17,1,48,1331*(RAISED_N+48+2*11+4*6)-RAISED_N**2+1)
    check(hcase[-1]==231025 and len(RAISED_WORDS)==1425,"four-anchor support budget")
    smaller_pair_cap(RAISED_N,11)
    spectral_low(hcase)
    diffuse=SPECTRAL_CASES[0]
    for c in (case,diffuse):
        spectral_low(c)
    candidates={tuple(ord(v)-65 for v in w) for w in CANDIDATE_WORDS}
    check(len(candidates)==257,"high-cost hint census")
    exceptional=[tuple(ord(c)-65 for c in w) for w in ("AAAAAMQQSQN","AAAAAMQSQQN")]
    raised_words={tuple(ord(v)-65 for v in w) for w in RAISED_WORDS}
    raised_single={tuple(ord(v)-65 for v in w) for w in RAISED_SINGLE}
    problems=list(all_jobs())
    problems.extend(fixed_jobs())
    for ell,limit in ((1,27),(2,21),(3,17)):
        problems.extend(heavy_jobs(ell,2,limit+1))
    for core,x,avail,w,goal,_ in four_layer_flags(2,12):
        seed=tuple((a,10) for a in core)+((x,w),)
        problems.append(("heavy",(seed,goal-1,w,avail)))
    slabs=slab_jobs()
    for a,rest in slabs:
        problems.extend(("slab",(a,(entry,))) for entry in rest)
    space3=space(11,3)
    support=space3.full^sum(space3.bit[x] for x in FRAME)
    root=space3.layers(space3.seed(FRAME),(),(support,)*4)[-1]
    singles=[("single",((0,1,11,t),121)) for t in (12,13,14)]
    singles.extend(("single",(FRAME,x)) for x,_ in orbits(space3,FRAME,root))
    check(len(singles)==56,"one-fourfold orbit census")
    tests=singles[:3]
    for q in exceptional:
        tests.extend(opposite_jobs(q))
    for q in sorted(raised_single):
        tests.extend(raised_opposite_jobs(q))
    tests.extend(singles[3:])
    for c in (case,hcase):
        for a in reversed(range(19)):
            for b in reversed(range(19-int(a==18))):
                tests.append(("sector",(c,(a,b),True)))
    tests.extend(("sector",(diffuse,i,False)) for i in range(17))
    tests.extend(("geometry",q) for q in sorted(candidates))
    tests.extend(("raised-geometry",q) for q in sorted(raised_words))
    tests.extend(problems)
    tests.extend(two_light_sheets_at_85())
    resources={}
    paired_resources={}
    verify_normalized_price()
    def work_order(job):
        tag,data=job
        if tag=="heavy" and data[2]==2:
            return (0,-pop(data[3]) if data[3] is not None else 0)
        return (1,0)
    tests.sort(key=work_order)
    witnesses={91:set(),RAISED_N:set()}
    other_unpriced=set()
    other_opposite=Counter()
    unpriced=set()
    opposite=Counter()
    jobs=Counter()
    with ProcessPoolExecutor(max_workers=min(12,os.cpu_count() or 1),
                             mp_context=multiprocessing.get_context("fork")) as pool:
        for tag,result in pool.map(main_worker,tests):
            jobs[tag]+=1
            if tag=="sector" and isinstance(result[1],tuple):
                witnesses[result[0]].update(result[1][1])
            elif tag=="raised-geometry":
                resources[result[0]]=result[2]
                paired_resources[result[0]]=result[3]
                if result[1]:
                    other_unpriced.add(result[0])
            elif tag=="raised-opposite":
                other_opposite[canonical_word(result[0][2])]+=int(result[1])
            elif tag=="geometry" and result[1]:
                unpriced.add(result[0])
            elif tag=="opposite":
                key=canonical_word(result[0][2])
                opposite[key]+=int(result[1])
    check(witnesses[RAISED_N]==raised_words,"exhaustive signed pricing for four restored anchors")
    check(other_unpriced.issubset(raised_single) and set(other_opposite)==raised_single and
          not any(other_opposite.values()),"restored anchor placements")
    check(witnesses[91]==candidates,"complete signed pricing over all words")
    check(unpriced.issubset(exceptional),"unpriced simultaneous charts")
    check(not any(opposite.values()),"opposite-height extension")
    check(set(opposite)==set(exceptional),"coverage of opposite-height certificates")
    check(set(resources)==raised_words,"one-anchor geometric pricing coverage")
    histograms,count=histogram_summary(resources)
    _,paired=histogram_summary(paired_resources)
    _,normalized=histogram_summary(paired_resources,24)
    check((count,paired,normalized)==(289,333,354),"successive one-anchor prices")
    print("one-anchor exclusions with paired shapes and with normalization:",paired,normalized)
    print("target multiplicity histograms before one-anchor pricing:",*histograms)
    print("one-anchor length-91 histograms excluded by clipped signed pricing:",count)
    print("p=11  locally compressed light sequences: maximum length <= 90")
    print(f"s(C_11^3) in [91,{RAISED_N+24}]; eta(C_11^3) in [81,{RAISED_N+14}]")
    print("forcing lengths by retained anchor count: 91 97 103 109",RAISED_N+24)
    print("four-anchor signed pricing:",RAISED_N,len(raised_words),len(raised_single))
    print("further fourfold caps: 10 8 7 6 5; further triple-or-higher caps: 12 10 9 7 6")
    print("L=4 at length 91: no further fourfold; <= 11 further double-or-heavier sites; light M2 <= 97")
    print("further double-or-heavier ceilings by L=1..4: 27 21 17 11")
    print("extremal tenfold site and zero padding give s(C_11^3) = eta(C_11^3) + 10")
    print("planar types at masses 17,18,19: 1142 61 1; outside a 19-slice <= 61")
    print("signed trace: 257 exceptional affine words; all excluded by compatible plane geometry")
    print("centered six-block face: 12 positive rational weights; implied second moment floor",face.numerator//face.denominator)
    print("interpolation block ranks (size, r5, r6): (90,37,49) (212,46,62)")
    print("exact tasks:", " ".join(k+"="+str(jobs[k]) for k in sorted(jobs)))
    check(histograms[0] - normalized + sum(histograms[1:3]) == 2308, "histogram count")
    print("PASS  reductions at length 91: 2308 histograms for L=1,2,3 and 63 for L=4")


if __name__=="__main__":
    main()
