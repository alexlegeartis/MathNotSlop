"""Four nonconvex faces in a nine-hexagon torus. Exact, standard-library replay."""

from fractions import Fraction as Fr
from itertools import combinations


if not __debug__:
    raise RuntimeError("Run without -O; checks use assertions.")


# Each row stands for a*x + b*y + c*z <= d.
Q = {0: (1, 2, 1, 1), 1: (-1, 0, 1, 1), 2: (1, -1, 1, 1),
     3: (-4, -5, -5, 5), 4: (0, -1, -1, 1), 5: (2, 5, -5, 5),
     6: (4, 11, -2, 3), 7: (-11, -6, 1, 3), 8: (6, -11, 4, 5)}
P = {i: Q[i] for i in range(6)}
T = {i: Q[i] for i in (6, 7, 8)}


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z - c*y, c*x - a*z, a*y - b*x


def slacks(H, p):
    return {i: row[3] - dot(row[:3], p) for i, row in H.items()}


def vertices(H):
    result = {}
    for i, j, k in combinations(H, 3):
        u, v, w = [H[a][:3] for a in (i, j, k)]
        det = dot(u, cross(v, w))
        if not det:
            continue
        p = tuple(Fr(H[i][3]*a + H[j][3]*b + H[k][3]*c, det)
                  for a, b, c in zip(cross(v, w), cross(w, u), cross(u, v)))
        vals = slacks(H, p)
        if min(vals.values()) >= 0:
            tight = ''.join(str(r) for r in sorted(vals) if not vals[r])
            assert result.setdefault(tight, p) == p
    assert len(set(result.values())) == len(result)
    return result


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def between(x, y, z):
    """Is y strictly between x and z?"""
    a, b = minus(y, x), minus(y, z)
    return cross(a, b) == (0, 0, 0) and dot(a, b) < 0


def edges(f):
    return {frozenset((a, b)) for a, b in zip(f, f[1:]+f[:1])}


def cycle(V, i):
    """In both simple polytopes sharing two row labels is adjacency."""
    labels = {s for s in V if str(i) in s}
    order = [min(labels)]
    while len(order) < len(labels):
        nxt = [s for s in labels - set(order) if len(set(s) & set(order[-1])) == 2]
        assert len(nxt) == (2 if len(order) == 1 else 1)
        order.append(min(nxt))
    assert len(set(order[0]) & set(order[-1])) == 2
    return order


def check():
    assert all(r[3] > 0 for r in Q.values())
    assert len({tuple(Fr(x, r[3]) for x in r[:3]) for r in Q.values()}) == 9
    p, q = vertices(P), vertices(Q)
    assert sorted(p) == "012 015 025 123 135 234 245 345".split()
    assert sorted(q) == "012 017 028 067 068 128 178 345 347 356 367 456 468 478".split()
    apices = {"012", "345"}
    for s in apices:
        assert p[s] == q[s] and min(slacks(T, p[s]).values()) > 0
    for s in set(p) - apices:
        assert min(slacks(T, p[s]).values()) < 0
    # Entries shared by two old rows on the boundary of the bore.
    hits = "017 028 128 347 356 456".split()
    assert [s for s in sorted(q) if s not in apices and s[1] < '6'] == hits
    for s in hits:
        a, b = [v for v in p if set(s[:2]) <= set(v)]
        assert len({a, b} & apices) == 1 and between(p[a], q[s], p[b])
    # The two caps are disjoint fans of three convex facets of Q.
    fans = [[set(cycle(q, i)) for i in ids] for ids in [(0, 1, 2), (3, 4, 5)]]
    assert set.union(*fans[0]).isdisjoint(set.union(*fans[1]))
    V = {s: x for s, x in {**p, **q}.items() if s not in apices}
    assert len(V) == len(set(V.values())) == 18
    faces = [cycle(V, i) for i in range(9)]
    assert all(len(f) == 6 for f in faces)
    for i, f in enumerate(faces):
        if i < 6:
            old, removed = cycle(p, i), cycle(q, i)
            assert set(f) == (set(old) | set(removed)) - apices
            assert len(set(removed) & set(hits)) == 2
        else:
            assert f == cycle(q, i)
        n = Q[i][:3]
        # Independent local turn test: the minority sign is reflex here.
        turns = [dot(n, cross(minus(V[b], V[a]), minus(V[c], V[b])))
                 for a, b, c in zip(f[-1:]+f[:-1], f, f[1:]+f[:1])]
        assert min(map(abs, turns)) > 0
        positive = sum(x > 0 for x in turns)
        assert positive != 3
        reflex = {s for s, x in zip(f, turns) if (x > 0) != (positive > 3)}
        assert reflex == ({s for s in f if s[1] >= '6'} if i < 6 else set())
        print(i, *f, " reflex:", *sorted(reflex))
    for i, j in combinations(range(9), 2):
        common = frozenset(faces[i]) & frozenset(faces[j])
        assert not common or (common in edges(faces[i]) and common in edges(faces[j]))
    assert len(set.union(*(edges(f) for f in faces))) == 27
    print("V=18, E=27, F=9; four nonconvex faces.")


if __name__ == "__main__":
    check()
