#!/usr/bin/env python3
"""Exact, dependency-free verification of the 15-line example."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, gcd

LINES = (
    (-1, -1, 1),
    (1, 0, 0),
    (5000, 500, 1),
    (0, 1, 0),
    (60, 90, -1),
    (80, 81, -1),
    (160, 15, -1),
    (82, 10, -1),
    (-1, 82, -1),
    (-15, -2, 1),
    (0, 0, 1),
    (-11, -18, 10),
    (222, 87, -89),
    (43, -1, -32),
    (500, 60, -11),
)
HISTOGRAM = (256, 413, 593, 634, 610, 531, 433, 279,
             197, 167, 85, 50, 22, 10, 6, 1)


def sign(x):
    return (x > 0) - (x < 0)


def cross(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    return (a1*b2-a2*b1, a2*b0-a0*b2, a0*b1-a1*b0)


def dot(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    return a0*b0+a1*b1+a2*b2


def canonical_ray(v):
    g = gcd(*v)
    assert g
    g *= sign(next(q for q in v if q))
    return tuple(q//g for q in v)


def extension_chambers(normals):
    """Find every projective sign vector, including at multiple crossings."""
    signatures = set()
    vertices = defaultdict(set)
    for a, b in combinations(range(len(normals)), 2):
        p = canonical_ray(cross(normals[a], normals[b]))
        vertices[p].update((a, b))
    for p, carriers in vertices.items():
        at_p = [sign(dot(w, p)) for w in normals]
        assert len(carriers) == at_p.count(0)
        for a in carriers:
            u = cross(normals[a], p)
            at_u = [sign(dot(w, u)) if not s else 0
                    for w, s in zip(normals, at_p)]
            for s, t in product((-1, 1), repeat=2):
                word = tuple(q or (t if i == a else s*at_u[i])
                             for i, q in enumerate(at_p))
                assert all(word)
                signatures.add(word if word[0] > 0 else tuple(-q for q in word))
    assert len(vertices) == 4102
    assert len(signatures) == 1 + sum(len(S)-1 for S in vertices.values())
    return signatures


def adjacent_pairs(triangles):
    multiplicities = Counter(pair for triple in triangles
                             for pair in combinations(triple, 2))
    return sum(comb(s, 2) for s in multiplicities.values())


def main():
    n = len(LINES)
    old = range(n)
    pairs = tuple(combinations(old, 2))
    normal = tuple(cross(LINES[i], LINES[j]) for i, j in pairs)
    assert len({canonical_ray(v) for v in normal}) == 105
    pos = {ij: a for a, ij in enumerate(pairs)}
    cs = {(i, j, k): sign(dot(normal[pos[i, j]], LINES[k]))
          for i, j, k in combinations(old, 3)}
    assert all(cs.values())
    assert min(abs(dot(normal[pos[i, j]], LINES[k]))
               for i, j, k in cs) == 1

    def det(i, j, k):
        parity = (-1) ** ((i > j) + (i > k) + (j > k))
        return parity * cs[tuple(sorted((i, j, k)))]

    base = {}
    for i, j, k in cs:
        kinds = {(det(h, j, k)*det(i, j, h),
                  det(i, h, k)*det(i, j, h))
                 for h in old if h not in (i, j, k)}
        if len(kinds) == 1:
            base[i, j, k], = kinds
    assert len(base) == 23 and adjacent_pairs(base) == 0

    pair_test = {(i, j): [(k, det(i, j, k)) for k in old if k not in (i, j)]
                 for i, j in pairs}
    hist = Counter()
    chambers = extension_chambers(normal)
    for signs in chambers:
        def pair(i, j):
            return signs[pos[i, j]] if i < j else -signs[pos[j, i]]
        triangles = [(i, j, k) for (i, j, k), wanted in base.items()
                     if (pair(j, k)*pair(i, j), -pair(i, k)*pair(i, j)) == wanted]
        for (i, j), tests in pair_test.items():
            k0, c0 = tests[0]
            a0, b0 = pair(k0, j)*c0, pair(i, k0)*c0
            if all(pair(k, j)*c == a0 and pair(i, k)*c == b0 for k, c in tests[1:]):
                triangles.append((i, j, n))
        hist[adjacent_pairs(triangles)] += 1
    assert len(chambers) == 4287
    assert dict(hist) == dict(enumerate(HISTOGRAM, 1))
    print("base: 15 simple lines, 23 triangles, 0 adjacent pairs")
    print("4287 straight extensions up to signs:", sorted(hist.items()))



def check_pseudoline():
    """Separate optional witness: one pseudoline does extend these lines."""
    n = len(LINES)
    full = (1 << n)-1
    topes, vertices = set(), {}
    for i, j in combinations(range(n), 2):
        p = cross(LINES[i], LINES[j])
        bits = (1 << i) | (1 << j)
        rest = full ^ bits
        s = sum(1 << k for k in range(n) if k not in (i, j) and dot(LINES[k], p) > 0)
        vertices[i, j] = (rest, s)
        for b in (0, 1 << i, 1 << j, bits):
            topes.update((s | b, (s | b) ^ full))
    assert len(topes) == 2*(1 + comb(n, 2))
    route = (8, 3, 0, 4, 5, 10, 7, 2, 6, 11, 1, 14, 9, 12, 13)
    assert set(route) == set(range(n)) and len(route) == n
    walk = [512]
    for i in route:
        walk.append(walk[-1] ^ (1 << i))
    assert set(walk) <= topes and walk[-1] == (walk[0] ^ full)
    def proj(w):
        return min(w, w ^ full)
    visited = {proj(w) for w in walk[:-1]}
    assert len(visited) == n
    before = []
    for w in {proj(w) for w in topes}:
        sides = tuple(i for i in range(n) if w ^ (1 << i) in topes)
        if len(sides) == 3:
            before.append((w, sides))
    assert len(before) == 23
    old = [T for w, T in before if w not in visited]
    new = []
    for k, w in enumerate(walk[:-1]):
        i, j = sorted((route[k-1], route[k]))
        rest, s = vertices[i, j]
        if (w & rest) in (s, s ^ rest):
            new.append((i, j, n))
    assert adjacent_pairs(old+new) == 0
    print("optional gallery: retained", len(old), "old triangles;",
          len(new), "new triangles, no adjacent pairs")


if __name__ == "__main__":
    main()
    check_pseudoline()
