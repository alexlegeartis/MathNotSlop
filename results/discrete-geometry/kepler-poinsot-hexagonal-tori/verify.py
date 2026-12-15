"""Exact checks for the finite words and two plane lists. No dependencies."""

from fractions import Fraction as Fr
from itertools import combinations

if not __debug__:
    raise RuntimeError("Assertions required; do not run with -O.")


SMALL = {
    7: [(-2, -3, 0), (0, -2, -1), (-3, -2, -3), (-1, -1, 2), (3, -2, -3), (0, 1, -2), (-2, 2, 0)],
    8: [(3, 4, -3), (2, 0, -3), (3, -4, 2), (-1, -4, -4), (4, -3, 4), (-1, -1, -3), (-3, -2, 2), (-1, 0, 3)],
}

WORDS = {
    9: '038715462',
    10: '0498153672',
    11: '07a91824653',
    12: '06ba18453792',
    13: '0169c8742b3a5',
    14: '08db395647a2c1',
    15: '0aed1c278365b94',
    16: '0cfe3d689b712a54',
    17: '09ge5a7864b3cd2f1',
}


def links(n, b):
    return [[(i + x) % n for x in (1, 1+b, b, -1, -1-b, -b)] for i in range(n)]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z - c*y, c*x - a*z, a*y - b*x


def vertex(rows, i, j, k):
    u, v, w = (rows[h][:3] for h in (i, j, k))
    det = dot(u, cross(v, w))
    assert det != 0
    a, b, c = (rows[h][3] for h in (i, j, k))
    return tuple(Fr(a*x+b*y+c*z, det)
                 for x, y, z in zip(cross(v, w), cross(w, u), cross(u, v)))


def side(rows, p, i):
    return dot(rows[i][:3], p) - rows[i][3]


def planes(n):
    if n < 9:
        return [p+(1,) for p in SMALL[n]]
    return [(t*t, t, 1, t**3) for t in [1+int(a,17) for a in WORDS[n]]]


def pairs():
    for r, s in combinations(range(6), 2):
        if s-r in (2, 3, 4):
            yield r, s


def between(a, b, c):
    return (a-b)*(c-b) < 0


def word_test(labels, b):
    for L in links(len(labels), b):
        t = [labels[j] for j in L]
        for r, s in pairs():
            assert not (between(t[r-1], t[s], t[(r+1) % 6]) and
                        between(t[s-1], t[r], t[(s+1) % 6]))


def plane_test(H, b):
    """Direct check, independent of the word criterion."""
    n = len(H)
    assert all(row[3] for row in H)
    V = {}
    for triple in combinations(range(n), 3):
        p = vertex(H, *triple)
        assert all(side(H, p, t) != 0 for t in range(n) if t not in triple)
        V[triple] = p
    triangles, edges = set(), set()
    ones = 0
    for i, L in enumerate(links(n, b)):
        assert i not in L and len(set(L)) == 6
        f = [tuple(sorted([i, a, c])) for a, c in zip(L, L[1:]+L[:1])]
        triangles.update(f)
        edges.update(tuple(sorted([i, a])) for a in L)
        # Edge r has endpoints V[f[r-1]], V[f[r]] and lies in plane L[r].
        def crosses(r, s):
            return side(H, V[f[r-1]], L[s]) * side(H, V[f[r]], L[s]) < 0
        for r, s in pairs():
            value = int(crosses(r, s)) + int(crosses(s, r))
            assert value < 2
            ones += value
    assert len(triangles) == 2*n and len(edges) == 3*n
    return ones


def normalized(w):
    return [sorted(w).index(x) for x in w]


def small_minima(rows):
    """Minimum absolute determinants of three normals and four augmented rows."""
    normals = [row[:3] for row in rows]
    assert all(r[3] == 1 for r in rows)
    m3 = min(abs(dot(a, cross(b, c))) for a, b, c in combinations(normals, 3))

    def sub(u, w):
        return tuple(v-z for v, z in zip(u, w))
    m4 = min(abs(dot(sub(a, d), cross(sub(b, d), sub(c, d))))
             for a, b, c, d in combinations(normals, 4))
    return m3, m4


def check():
    blocks = sorted(set(WORDS) - {13})
    for n in range(7, 18):
        b = 3 if n == 13 else 2
        ones = plane_test(planes(n), b)
        assert ones == [30, 38, 42, 52, 62, 62, 72, 80, 82, 90, 100][n-7]
        if n < 9:
            assert small_minima(planes(n)) == (n-6, 1)
        if n >= 9:
            word = [int(a, 17) for a in WORDS[n]]
            assert sorted(word) == list(range(n))
            word_test(word, b)
            if n != 13:
                assert normalized(word[:6]) == [0, 2, 5, 4, 1, 3]
        print(n, "faces:", 9*n-ones, "pass neither,", ones, "pass one test, 0 pass both")
    assert all(any(n-m in blocks for m in blocks) for n in range(18, 27))
    print("Common prefix order and all nine starting sizes for the induction checked.")


if __name__ == "__main__":
    check()
