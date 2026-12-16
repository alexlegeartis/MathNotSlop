#!/usr/bin/env python3
"""Exact verifier for the thirty-point lower bound on E(7,7).

Each (X,Y,W) is the affine point (X/W,Y/W), with W positive.
Run without -O so the certificate checks remain enabled.
"""
from collections import Counter
from itertools import combinations, permutations
from math import comb

P = (
    (0, 0, 1), (0, 1, 3000001), (-58240, 1, 3761942),
    (-228538, 1, 5989973), (-229303, 1, 6000001), (-231963, 1, 1),
    (-249217, 1, 67403), (-286491, 1, 232152), (-295053, 1, 246623),
    (-330329, 1, 53354), (-331844, 1, 44972), (-382374, 1, 302490),
    (-387718, 1, 305875), (-667961, 1, 877225), (-669118, 1, 879173),
    (-670371, 1, 1928959), (-801551, 1, 1719380), (-806954, 1, 1753421),
    (-808059, 1, 1768978), (-899515, 1, 2349455), (-899896, 1, 2351003),
    (-902183, 1, 2368081), (-917187, 1, 2462210), (-917282, 1, 2463692),
    (-945820, 1, 2671644), (-975416, 1, 2839466), (-975431, 1, 2840046),
    (-981498, 1, 2879738), (-998066, 1, 2987647), (-1000000, 1, 3000001),
)
V = tuple(range(len(P)))
assert len(P) == 30 and all(w > 0 for _, _, w in P)


def determinant(a, b, c):
    x, y, z = P[a]
    u, v, w = P[b]
    r, s, t = P[c]
    return x * (v*t - w*s) - y * (u*t - w*r) + z * (u*s - v*r)


D = {}
minimum = None
triangles = list(combinations(V, 3))
for a, b, c in triangles:
    d = determinant(a, b, c)
    assert d != 0, (a, b, c)
    minimum = abs(d) if minimum is None else min(minimum, abs(d))
    s = 1 if d > 0 else -1
    D[a, b, c] = D[b, c, a] = D[c, a, b] = s
    D[b, a, c] = D[a, c, b] = D[c, b, a] = -s
assert minimum == 15


inside = {}
for a, b, c in triangles:
    s = D[a, b, c]
    inside[a, b, c] = sum(
        1 << p for p in V if p not in (a, b, c)
        and D[a, b, p] == D[b, c, p] == D[c, a, p] == s
    )
histogram = Counter(m.bit_count() for m in inside.values())
assert histogram == {0: 1199, 1: 1287, 2: 710, 3: 739, 4: 125}


convex = 0
for Q in combinations(V, 7):
    mask_q = sum(1 << p for p in Q)
    covered = 0
    for T in combinations(Q, 3):
        covered |= inside[T]
        if covered & mask_q:
            break
    else:
        convex += 1
        assert covered, ("empty convex heptagon", Q)
assert convex == 232778


cycles = correct_turns = simple = 0
for T, mask in inside.items():
    if mask.bit_count() != 4:
        continue
    a, b, c = T
    interior = [p for p in V if mask >> p & 1]
    for path in permutations((b, c, *interior)):
        Q = (a, *path)
        cycles += 1
        if any(D[Q[i-1], p, Q[(i+1) % 7]] != (1 if p in T else -1)
               for i, p in enumerate(Q)):
            continue
        correct_turns += 1
        edges = list(zip(Q, Q[1:] + Q[:1]))
        if any(D[u, v, x] != D[u, v, y] and D[x, y, u] != D[x, y, v]
               for (u, v), (x, y) in combinations(edges, 2)
               if len({u, v, x, y}) == 4):
            continue
        simple += 1
        raise AssertionError(("simple pseudo-triangle on seven vertices", Q))
assert (cycles, correct_turns, simple) == (90000, 1696, 0)

print("minimum absolute homogeneous determinant:", minimum)
print("triangle occupancies:", [histogram[k] for k in range(5)])
print("seven-subsets, convex, empty convex:", comb(len(P), 7), convex, 0)
print("cycles, correct turns, simple:", cycles, correct_turns, simple)

