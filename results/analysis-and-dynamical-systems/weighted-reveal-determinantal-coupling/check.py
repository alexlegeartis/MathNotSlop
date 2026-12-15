"""Exact rational checks of the weighted-reveal monotone coupling.

Run: python3 check.py (standard library). This enumerates all branches,
not just some sample runs. It is a small-instance check, not a sampler.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from random import Random


def subsets(sites):
    for k in range(len(sites) + 1):
        yield from combinations(sites, k)


def determinant(table):
    a = [list(row) for row in table]
    det = F(1)
    for i in range(len(a)):
        j = next((r for r in range(i, len(a)) if a[r][i]), None)
        if j is None:
            return F(0)
        if i != j:
            a[i], a[j] = a[j], a[i]
            det *= -1
        det *= a[i][i]
        for r in range(i + 1, len(a)):
            ratio = a[r][i] / a[i][i]
            a[r] = [u - ratio * v for u, v in zip(a[r], a[i])]
    return det


def inclusion(k, s):
    return determinant([[k[i][j] for j in s] for i in s])


def condition(k, i, bit):
    ids = [j for j in range(len(k)) if j != i]
    divisor = k[i][i] - (1 - bit)
    return tuple(tuple(k[j][l] - k[j][i] * k[i][l] / divisor
                       for l in ids) for j in ids)


def joint(p, q):
    """Map (lower set, upper set) to its exact probability."""
    @lru_cache(None)
    def visit(indices, a, b):
        m = len(indices)
        if m == 0:
            return {(frozenset(), frozenset()): F(1)}
        l = [a[i][i] for i in range(m)]
        u = [b[i][i] for i in range(m)]
        assert all(0 <= x <= y <= 1 for x, y in zip(l, u))
        done = all(x in (0, 1) for x in l)
        if done:
            # A fixed reveal order suffices to sample the residual upper law.
            w = [F(i == 0) for i in range(m)]
        elif any(x == y for x, y in zip(l, u)):
            w = [F(x == y) for x, y in zip(l, u)]
        else:
            w = [x * (1 - x) / (y - x) for x, y in zip(l, u)]
        total = sum(w)
        assert total > 0
        out = defaultdict(F)
        for i, z in enumerate(w):
            if not z:
                continue
            rest = indices[:i] + indices[i + 1:]
            for bit, prob in enumerate((1 - u[i], u[i])):
                if not prob:
                    continue
                lower = int(l[i]) if done else bit
                assert lower <= bit
                nxt = visit(rest, condition(a, i, lower), condition(b, i, bit))
                for (x, y), mass in nxt.items():
                    xx = x | {indices[i]} if lower else x
                    yy = y | {indices[i]} if bit else y
                    out[xx, yy] += z * prob * mass / total
        assert sum(out.values()) == 1
        return dict(out)

    result = visit(tuple(range(len(p))), p, q)
    visit.cache_clear()
    return result


def check(a, b):
    dist = joint(a, b)
    assert all(x <= y and weight > 0 for (x, y), weight in dist.items())
    for s in subsets(range(len(a))):
        required = frozenset(s)
        for j, kernel in enumerate((a, b)):
            got = sum(w for xy, w in dist.items() if required <= xy[j])
            assert got == inclusion(kernel, s)
    return dist


def product(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def orthogonal(n, rng):
    # Product of rational Householder reflections.
    o = tuple(tuple(F(i == j) for j in range(n)) for i in range(n))
    for _ in range(2):
        v = [rng.randint(1, 4) for _ in range(n)]
        norm = sum(x * x for x in v)
        h = tuple(tuple(F(i == j) - F(2 * v[i] * v[j], norm)
                        for j in range(n)) for i in range(n))
        o = product(h, o)
    return o


def projection(o, k):
    return tuple(tuple(sum((x * y for x, y in zip(u[:k], v[:k])), F(0))
                       for v in o) for u in o)


def main():
    rng = Random(1510)
    num = 0
    for n in range(1, 7):
        o = orthogonal(n, rng)
        for l in range(n + 1):
            for u in range(l, n + 1):
                check(projection(o, l), projection(o, u))
                num += 1
    v = (1, 1, -1, -1)
    a = ((F(1, 4),) * 4,) * 4
    b = tuple(tuple(F(i == j) - F(x * y, 4) for j, y in enumerate(v))
              for i, x in enumerate(v))
    dist = check(a, b)
    gap = tuple(tuple(x - y for x, y in zip(r, s)) for r, s in zip(b, a))
    for ij in combinations(range(4), 2):
        assert sum(w for (x, y), w in dist.items() if y - x == set(ij)) == F(1, 6)
    assert inclusion(gap, (0, 1)) == 0
    print(f"{num + 1} projection pairs: all inclusion probabilities verified.")
    print("Four-site example: difference mass 1/6, target mass 0.")


if __name__ == "__main__":
    main()
