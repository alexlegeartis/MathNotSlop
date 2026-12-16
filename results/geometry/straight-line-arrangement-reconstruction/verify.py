"""Exact replay of the four straight-line pairs and 135 eight-line types."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product, permutations
from math import gcd
from pathlib import Path
import sys


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def normalized(v):
    d = gcd(*v)
    assert d
    d *= (1 if next(x for x in v if x) > 0 else -1)
    return tuple(x // d for x in v)


def line(m, b):
    return (-m, 1, -b)


def geometric_faces(lines):
    n = len(lines)
    all_mask = (1 << n) - 1
    vertices = {normalized(cross(a, b)) for a, b in combinations(lines, 2)}
    assert any(dot(v, a) for v in vertices for a in lines)
    face_vertices, facets = defaultdict(set), defaultdict(set)
    for v in vertices:
        values = [dot(v, a) for a in lines]
        zero = [i for i, value in enumerate(values) if not value]
        pos = sum(1 << i for i, value in enumerate(values) if value > 0)
        p = next(i for i, value in enumerate(values) if value)
        # At v, move in either direction along the ray of line i.
        # All other lines through v have nonzero sign there.
        for i in zero:
            w = cross(lines[i], lines[p])
            local = [dot(w, lines[j]) for j in zero if j != i]
            assert all(local)
            for d in (-1, 1):
                ray = pos | sum(1 << j for j in zero if j != i and
                                d * dot(w, lines[j]) > 0)
                for mask in (ray, ray | (1 << i)):
                    face = min(mask, all_mask ^ mask)
                    face_vertices[face].add(v)
                    facets[face].add(i)
    assert face_vertices.keys() == facets.keys()
    assert all(len(face_vertices[face]) == len(facets[face]) for face in facets)
    degree = {face: len(ls) for face, ls in facets.items()}
    h = Counter(degree.values())
    tri = sorted(tuple(sorted(ls)) for ls in facets.values() if len(ls) == 3)
    adjacency = Counter()
    for face, ls in facets.items():
        if len(ls) == 3:
            other = [min(face ^ (1 << i), all_mask ^ face ^ (1 << i)) for i in ls]
            assert len(set(other)) == 3 and all(q in degree for q in other)
            adjacency[tuple(sorted(degree[q] for q in other))] += 1
    return len(vertices), h, tri, adjacency


def triple_signs(lines):
    return {ijk: dot(cross(lines[ijk[0]], lines[ijk[1]]), lines[ijk[2]])
            for ijk in combinations(range(len(lines)), 3)}


def affine(m, b, use_infinity=True):
    a = [line(i, j) for i, j in zip(m, b)]
    return a + [(0, 0, 1)] if use_infinity else a


def check_pair(a, b, perm, fa, fb, versus=None):
    n = len(a)
    A, B = geometric_faces(a), geometric_faces(b)
    assert (A[:2], B[:2]) == (fa, fb)
    assert sorted(tuple(sorted(perm[i] for i in q)) for q in A[2]) == B[2]
    assert len(set(perm)) == n
    if versus is not None:
        mu, wa, wb = versus
        assert A[3][mu] == wa and B[3][mu] == wb and wa != wb
    else:
        assert fa != fb
    print(n, "lines:", A[:2], B[:2], "triangle map:", tuple(perm),
          "triangles:", len(A[2]))


def four_pairs():
    A7 = affine(range(6), (0, -1, 0, -1, 0, -1))
    B7 = affine(range(6), (0, 2, 0, -3, 0, -5))
    check_pair(A7, B7, (2, 5, 6, 1, 4, 3, 0),
               (17, {3: 11, 4: 6, 5: 3}), (17, {3: 11, 4: 7, 5: 1, 6: 1}))
    A8, B8 = A7 + [(-7,4,2)], B7 + [(-2,1,-5)]
    check_pair(A8, B8, (5, 4, 1, 6, 3, 2, 7, 0),
               (24, {3: 13, 4: 10, 5: 3, 6: 1}), (22, {3: 13, 4: 10, 5: 3}))
    m = (0, 4, 8, 10, 13, 15, 19, 21)
    A9 = affine(m, (-10, 1, -4, -4, 0, -18, 0, 8))
    B9 = affine(m, (-10, -1, -4, -4, 0, -18, 0, 8))
    check_pair(A9, B9, range(9), (36, {3: 14, 4: 15, 5: 6, 6: 2}),
               (36, {3: 14, 4: 15, 5: 6, 6: 2}), ((4,4,6),3,7))
    A10 = affine(range(10), (1, -12, 12, 0, -14, 8, -16, -20, 18, 0), False)
    B10 = affine(range(10), (-1, -12, 12, 0, -14, 8, -16, -20, 18, 0), False)
    check_pair(A10, B10, range(10), (45, {3: 15, 4: 24, 5: 3, 6: 4}),
               (45, {3: 15, 4: 23, 5: 5, 6: 3}))
    for a, b, unique in ((A9, B9, (1,4,6)), (A10, B10, (0,3,9))):
        sa, sb = triple_signs(a), triple_signs(b)
        assert all(sa.values()) and all(sb.values())
        assert [i for i in sa if sa[i] * sb[i] < 0] == [unique]
    print("Adjacency invariant for order nine: 3 vs 7.")


def wiring_triangles(word):
    n = 7
    order = list(range(n))
    w = [int(x)-1 for x in word]
    assert len(w) == 21 and all(0 <= j < n-1 for j in w)
    prefixes = [(1 << j)-1 for j in range(n+1)]
    topes = set(prefixes)
    seen = set()
    for j in w:
        a, b = order[j:j+2]
        assert a < b and (a, b) not in seen
        seen.add((a, b))
        order[j:j+2] = b, a
        prefixes[j+1] ^= (1 << a) | (1 << b)
        topes.add(prefixes[j+1])
    assert order == list(reversed(range(n))) and len(seen) == 21
    assert len(topes) == 29
    triangles = []
    for x in topes:
        facets = [i for i in range(n) if x ^ (1 << i) in topes]
        if x ^ ((1 << n)-1) in topes:
            facets.append(n)
        if len(facets) == 3:
            triangles.append(tuple(facets))
    return triangles


def canonical_typed(left, right, neighbors):
    # An incidence isomorphism preserves the degrees of element vertices.
    groups = defaultdict(list)
    for i in left:
        groups[len(neighbors[i])].append(i)
    groups = [groups[d] for d in sorted(groups)]
    relabels = product(*(permutations(g) for g in groups))
    def record(blocks):
        perm = {i: k for k, i in enumerate(x for part in blocks for x in part)}
        return tuple(sorted(tuple(sorted(perm[i] for i in neighbors[j]))
                            for j in right))
    return (len(left), min(map(record, relabels)))


def canonical_incidence(triangles, n):
    neighbors = [set() for _ in range(n+len(triangles))]
    for j, tri in enumerate(triangles, n):
        for i in tri:
            neighbors[i].add(j)
            neighbors[j].add(i)
    remaining, keys = set(range(len(neighbors))), []
    while remaining:
        v = min(remaining)
        component = [v]
        remaining.remove(v)
        for i in component:
            for j in neighbors[i] & remaining:
                component.append(j)
                remaining.remove(j)
        left = [i for i in component if i < n]
        right = [i for i in component if i >= n]
        typed = canonical_typed(left, right, neighbors)
        # In a cubic component a graph isomorphism could interchange parts.
        # Checking both gives an invariant even without distinguished parts.
        if all(len(neighbors[i]) == 3 for i in left):
            typed = min(typed, canonical_typed(right, left, neighbors))
        keys.append(typed)
    return tuple(sorted(keys))


def eight_simple(word_text):
    words = word_text.splitlines()
    assert len(words) == len(set(words)) == 135
    types, hist = set(), Counter()
    for word in words:
        triangles = wiring_triangles(word)
        hist[len(triangles)] += 1
        types.add(canonical_incidence(triangles, 8))
    assert len(types) == 135
    assert hist == {8: 11, 9: 32, 10: 32, 11: 21, 12: 23, 13: 10, 14: 4, 15: 1, 16: 1}
    print("Order eight, simple: 135 distinct triangle-incidence graphs.")
    print("Histogram by number of triangles:", dict(sorted(hist.items())))
    print("Word list SHA-256:", sha256(word_text.encode()).hexdigest())


if __name__ == "__main__":
    four_pairs()
    words = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("eight-words.txt")
    eight_simple(words.read_text(encoding="ascii"))
