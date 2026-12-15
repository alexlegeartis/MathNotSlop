"""Exact seeds and construction for embedded hexagonal tori. Standard library only.

python3 verify.py             # three seeds and their first extensions
python3 verify.py 17 --faces  # check and print rational coordinates of all faces
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O; this file relies on assertions.")


# Row (a,b,c,d) means a*x + b*y + c*z = d. Sources are in note.tex.
SEEDS = {
    7: [(0, 4, 1, 24), (2, 0, 1, -24), (5, -5, 7, -42), (-5, 5, 7, -42),
        (-2, 0, 1, -24), (0, 4, -1, -24), (0, 0, -1, -4)],
    8: [(0, 4, 1, 12), (-2, 0, -1, 12), (-1, 1, -1, 5), (0, 0, -1, 9),
        (-1, 1, 1, -5), (2, 0, -1, 12), (0, -4, 1, 12), (0, 0, -1, -2)],
    9: [(6, -11, 4, 5), (-11, -6, 1, 3), (4, 11, -2, 3), (0, -1, -1, 1),
        (-4, -5, -5, 5), (2, 5, -5, 5), (1, -1, 1, 1), (-1, 0, 1, 1),
        (1, 2, 1, 1)],
}


def build(N):
    """Return the ordered list of planes in the construction."""
    if N < 7:
        raise ValueError("At least seven faces are required.")
    n = 7 + (N-7) % 3
    k = (N-n)//3
    H = SEEDS[n]
    if not k:
        return H
    D = 10*(3*k+1)
    R = 1000000*D**3
    t = F(1, 1000*k*R**4)
    K = []
    for j in range(k+1):
        for i in range(3):
            a, b, c, d = H[i]
            shifts = F(3*j*(j-1)//2+j*(i+1), D)
            K.append((a, b, c+j*t, d-shifts*t))
    return K + H[3:]


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def minus(u, v):
    return tuple(x-y for x, y in zip(u, v))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z-c*y, c*x-a*z, a*y-b*x


def vertex(H, triple):
    i, j, k = triple
    u, v, w = [H[t][:3] for t in triple]
    d = dot(u, cross(v, w))
    assert d
    return tuple(F(x*H[i][3]+y*H[j][3]+z*H[k][3], d)
                 for x, y, z in zip(cross(v, w), cross(w, u), cross(u, v)))


def label(n, x, y, z):
    return tuple(sorted([x%n, y%n, z%n]))


def tri(n, i, k):
    return label(n, i, i+k, i+3)


def ring(n, i):
    L = [i+k for k in (1, 3, 2, -1, -3, -2)]
    return [label(n, i, a, b) for a, b in zip(L, L[1:]+L[:1])]


def edges(r):
    return zip(r, r[1:]+r[:1])


def side(h, p):
    return dot(h[:3], p) - h[3]


def inside(h, face, p):
    """Odd-even horizontal ray test in a coordinate projection, boundary included."""
    k = next(i for i in range(3) if h[i])
    a, b = (k+1) % 3, (k+2) % 3
    count = 0
    for x, y in edges(face):
        u = (p[a]-x[a])*(y[b]-x[b]) - (p[b]-x[b])*(y[a]-x[a])
        if not u and all(min(x[j], y[j]) <= p[j] <= max(x[j], y[j]) for j in (a, b)):
            return True
        if (x[b] > p[b]) != (y[b] > p[b]) and (u < 0) == (y[b] > x[b]):
            count += 1
    return bool(count % 2)


def check_seed(n, H, V):
    """Check the horizontal slab used in the proof."""
    z_high = min(V[tri(n, i, j)][2] for i in (-3, -2, -1) for j in (1, 2))
    z_low = max(V[tri(n, i, j)][2] for i in (0, 1, 2) for j in (1, 2))
    assert (z_high, z_low) == {7: (4, -6), 8: (2, -5), 9: (F(13, 72), -F(28, 69))}[n]
    # Each horizontal level crosses the three edges away from any third plane.
    for i, j in combinations(range(3), 2):
        for k, h in enumerate(H):
            if k in (i, j):
                continue
            values = [side(h, vertex([H[i], H[j], (0, 0, 1, z)], (0, 1, 2)))
                      for z in (-F(1, 10), F(0))]
            assert values[0]*values[1] > 0


def simple(r, h):
    """Test strict turns and separation of every pair of nonadjacent sides."""
    def det(a, b, c):
        return dot(h[:3], cross(minus(b, a), minus(c, a)))
    assert len(set(r)) == 6
    for j in range(6):
        assert det(r[j-1], r[j], r[(j+1) % 6])
    for j, k in combinations(range(6), 2):
        if k-j in (2, 3, 4):
            a, b, c, d = r[j-1], r[j], r[k-1], r[k]
            assert det(a, b, c)*det(a, b, d) > 0 or det(c, d, a)*det(c, d, b) > 0


def check(n, verbose=False):
    H = build(n)
    assert len(H) == n
    V = {tri(n, i, j): vertex(H, tri(n, i, j)) for i in range(n) for j in (1, 2)}
    assert len(V) == len(set(V.values())) == 2*n
    assert all((side(h, p) == 0) == (i in v)
               for v, p in V.items() for i, h in enumerate(H))
    if n in SEEDS:
        check_seed(n, H, V)

    Q = [[V[v] for v in ring(n, i)] for i in range(n)]
    E = {}
    for i, r in enumerate(Q):
        simple(r, H[i])
        for a, b in edges(r):
            E.setdefault(tuple(sorted((a, b))), []).append(i)
        if verbose:
            print(i, " ".join("(" + ",".join(map(str, p)) + ")" for p in r))
    assert len(E) == 3*n and all(len(L) == 2 for L in E.values())
    assert len(set(map(tuple, E.values()))) == 3*n

    crossings = 0
    for (x, y), pair in E.items():
        for i, h in enumerate(H):
            a, b = side(h, x), side(h, y)
            if i not in pair and a*b < 0:
                p = tuple(F(a*v-b*u, a-b) for u, v in zip(x, y))
                assert side(h, p) == 0 and not inside(h, Q[i], p)
                crossings += 1
    if n <= 12:
        assert crossings == [10, 12, 12, 25, 36, 42][n-7]
    print(f"{n} faces: {crossings} transverse crossings of other planes, all outside the faces")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="*", default=list(range(7, 13)))
    parser.add_argument("--faces", action="store_true")
    args = parser.parse_args()
    for N in args.sizes:
        check(N, args.faces)
