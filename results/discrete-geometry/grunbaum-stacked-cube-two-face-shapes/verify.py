"""Check one Figure 6 realization with exact integer arithmetic.

Only Python 3's standard library is needed.  Run without -O.
All positions are multiplied by a single common denominator.
"""
from collections import Counter
from itertools import combinations
from math import gcd

if not __debug__:
    raise SystemExit("Remove the optimization flag (-O or -OO).")

# cos d = 399/401, sin d = 40/401; h = (sin d)^2/2; c = 2 cos d.
SCALE = 401**5
c = 798 * 401**4
h = 800 * 401**3
w2 = SCALE**2 + h*h
ZERO = (0, 0, 0)


def sub(p, q):
    return tuple(x-y for x, y in zip(p, q))


def dot(p, q):
    return sum(x*y for x, y in zip(p, q))


def cross(p, q):
    a, b, t = p
    x, y, z = q
    return b*z-t*y, t*x-a*z, a*y-b*x


def primitive(v):
    g = gcd(gcd(v[0], v[1]), v[2])
    return tuple(x//g for x in v)


def cycle(f):
    return list(zip(f, f[1:]+f[:1]))


def point(normal, sign, u, v, out):
    # C is the corner with both tangential coordinates zero.
    r = [0, 0, 0]
    r[normal] = (c if sign > 0 else 0) + sign*out
    r[(normal+1) % 3] = u
    r[(normal+2) % 3] = v
    return tuple(r)


def patch(normal, sign):
    def p(u, v, out):
        return point(normal, sign, u, v, out)
    C, D = p(0, 0, 0), p(0, c, 0)
    A, B = [], []
    x, y = 1, 0
    for i in range(6):
        r = SCALE if i % 2 else c
        d = 401**i
        assert (r*x) % d == (r*y) % d == 0
        t = h if i % 2 else 0
        A.append(p(r*x//d, t, r*y//d))
        B.append(p(r*x//d, t+c, r*y//d))
        x, y = 399*x - 40*y, 40*x + 399*y
    for i in range(5):
        yield C, A[i], A[i+1]
        yield D, B[i], B[i+1]
        yield A[i], A[i+1], B[i+1], B[i]
    yield A[5], C, D, B[5]


def check_face(f):
    edges = [sub(q, p) for p, q in cycle(f)]
    lengths = sorted(dot(e, e) for e in edges)
    a, b = edges[:2]
    if len(f) == 3:
        assert lengths == sorted([w2, w2, c*c])
    else:
        assert len(f) == 4
        assert lengths == sorted([w2, w2, c*c, c*c])
        assert sub(f[2], f[3]) == a and sub(f[3], f[0]) == b
        assert abs(dot(a, b)) == c*h
    assert cross(a, b) != ZERO
    return primitive(cross(a, b))


def section(f, origin, normal, direction):
    """Interval where polygon f meets the other polygon's plane.

    Project to a common line coordinate; store reduced rational endpoints.
    """
    from fractions import Fraction
    z = [dot(sub(p, origin), normal) for p in f]
    s = [dot(p, direction) for p in f]
    values = []
    for i, b in enumerate(z):
        a = z[i-1]
        if b == 0:
            values.append(s[i])
        if a*b < 0:
            values.append(Fraction(a*s[i]-b*s[i-1], a-b))
    if values:
        return min(values), max(values)
    return None


def check_pair(f, g, nf, ng):
    shared = set(f).intersection(g)
    assert len(shared) <= 2
    if len(shared) == 2:
        for polygon in (f, g):
            assert any({a, b} == shared for a, b in cycle(polygon))
    line = cross(nf, ng)
    if line == ZERO:
        assert dot(sub(f[0], g[0]), nf) != 0
        return
    d = primitive(line)
    a, b = section(f, g[0], ng, d), section(g, f[0], nf, d)
    if not a or not b:
        assert not shared
        return
    lo, hi = max(a[0], b[0]), min(a[1], b[1])
    if not shared:
        assert lo > hi
    else:
        p = [dot(v, d) for v in shared]
        assert (lo, hi) == (min(p), max(p))


faces = [f for k in range(3) for sign in (-1, 1) for f in patch(k, sign)]
edges = Counter(tuple(sorted(edge)) for f in faces for edge in cycle(f))
vertices = {p for f in faces for p in f}
assert (len(vertices), len(edges), len(faces)) == (68, 162, 96)
assert set(edges.values()) == {2}
assert Counter(map(len, faces)) == {3: 60, 4: 36}
normals = [check_face(f) for f in faces]
for i, j in combinations(range(len(faces)), 2):
    check_pair(faces[i], faces[j], normals[i], normals[j])
print("68 vertices, 162 edges, 60 congruent triangles, 36 congruent parallelograms.")
print("All 4560 pairs: distinct planes, no intersections beyond shared vertices and edges.")
