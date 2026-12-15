"""A rational construction of a hexagonal tube, using only the standard library.

Run as: python3 verify.py [m]
Checks the small-width inequalities and the complete face incidence table.
Use --faces to print the six rational vertices of every face in boundary order.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Assertions required; do not run with -O.")


def sub(p, q):
    return tuple(x-y for x, y in zip(p, q))


def cross(p, q):
    a, b, c = p
    x, y, z = q
    return b*z-c*y, c*x-a*z, a*y-b*x


def dot(a, p):
    return sum(x*y for x, y in zip(a, p))


def evaluate(f, p):
    return dot(f[:3], p) + f[3]


def inward(f, p):
    t = evaluate(f, p)
    assert t
    return f if t > 0 else tuple(-x for x in f)


def inverse(rows):
    a, b, c = [f[:3] for f in rows]
    d = dot(a, cross(b, c))
    return [tuple(F(x, d) for x in w)
            for w in (cross(b, c), cross(c, a), cross(a, b))]


def tube(m, verbose=False):
    if m < 5:
        raise ValueError("Use at least five corners.")
    I = range(m)

    def point(i):
        t = 1 + i % m
        return t, t**2, t**3

    def plane(i):
        a, b, c = (point(j)[0] for j in (i-1, i, i+1))
        return a*b+a*c+b*c, -a-b-c, 1, -a*b*c

    def u(i):
        return inward(plane(i-1), point(i+1))

    def v(i):
        return inward(plane(i+1), point(i-1))

    cols = {i: inverse((u(i), v(i), plane(i))) for i in I}
    limit = []
    radius = []
    for i in I:
        X, Y, Z = cols[i]
        for f, T, S in [(v(i+1), X, Y), (u(i-1), Y, X)]:
            c = evaluate(f, point(i))
            d, a, b = -dot(f, T), dot(f, S), dot(f, Z)
            assert d > 0 and c > 0
            limit.append(c / (1 + d + abs(a) + abs(b)))
            M = max(sum(abs(x) for x in row) for row in zip(X, Y, Z))
            radius.append(M * max(1, (1 + abs(a) + abs(b))/d))

    sep = []
    for i, j in combinations(I, 2):
        if j-i in (1, m-1):
            continue
        h = cross(sub(point(i+1), point(i)), sub(point(j+1), point(j)))
        assert abs(dot(h, sub(point(j), point(i)))) >= 1
        sep.append(F(1, sum(abs(x) for x in h)))
    w = min(min(limit), min(sep)/(2*max(radius)))/2
    assert 0 < w < min(limit) and 2*max(radius)*w < min(sep)

    # Normals of the moment-curve bend forms have final coordinate one.
    assert len({plane(i)[:3] for i in I}) == m

    def face(i, sign):
        X, Y, Z = cols[i]
        z = sign*w

        def actual(x, y):
            return tuple(p+x*a+y*b+z*c for p, a, b, c in zip(point(i), X, Y, Z))

        def xmax(y):
            f = v(i+1)
            # sign of f_i(P_{i+2})
            target = inward(plane(i), point(i+2))[2]*z
            return (target-evaluate(f, actual(0, y)))/dot(f, X)

        def ymax(x):
            f = u(i-1)
            target = inward(plane(i), point(i-2))[2]*z
            return (target-evaluate(f, actual(x, 0)))/dot(f, Y)

        assert min(xmax(-w), xmax(w), ymax(-w), ymax(w)) > w
        coords = [(-w, -w), (xmax(-w), -w), (xmax(w), w),
                  (w, w), (w, ymax(w)), (-w, ymax(-w))]
        vertices = [actual(x, y) for x, y in coords]
        assert len(set(vertices)) == 6 and all(evaluate(plane(i), p) == z for p in vertices)
        return vertices

    faces = {k: face(*k) for k in product(I, (-1, 1))}
    at_vertex, at_edge = defaultdict(set), defaultdict(set)
    for k, row in faces.items():
        if verbose:
            print(k, " ".join("(" + ",".join(map(str, p)) + ")" for p in row))
        for p, q in zip(row, row[1:]+row[:1]):
            at_vertex[p].add(k)
            at_edge[frozenset((p, q))].add(k)
    assert len(at_vertex) == 4*m and all(len(r) == 3 for r in at_vertex.values())
    assert len(at_edge) == 6*m and all(len(r) == 2 for r in at_edge.values())
    adjacency = Counter(frozenset(r) for r in at_edge.values())
    assert all(k == 1 for k in adjacency.values())
    assert all(frozenset(pair) in adjacency for r in at_vertex.values() for pair in combinations(r, 2))
    for i, s in faces:
        steps = Counter((j-i) % m for pair in adjacency if (i, s) in pair
                        for j, t in pair if (j, t) != (i, s))
        assert steps == Counter({1: 2, m-1: 2, 2: 1, m-2: 1})
    print(f"m={m}: width parameter {w}; V={4*m}, E={6*m}, F={2*m}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, nargs="?", default=5)
    parser.add_argument("--faces", action="store_true")
    args = parser.parse_args()
    tube(args.m, args.faces)
