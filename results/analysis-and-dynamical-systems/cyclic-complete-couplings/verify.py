"""Check the separating statistic for Z/9Z using exact integers only.

No dependencies. Run python3 verify.py. All output translations are quotiented
out by fixing sigma[0] = 0; no probability assumption is made here.
"""
from collections import Counter
from itertools import permutations, product

G = range(9)
H = (1, 4, 7)
WEIGHT = {1: 1, 4: -1, 7: 0}


def orbit(points):
    return frozenset(frozenset((x + t) % 9 for x in points) for t in G)


def A(r):
    return orbit([0, r, 2 * r, 3 * r])


def B(s):
    return orbit([0, 3, s, s + 3])


def admissible(sigma):
    return all(len({sigma[r + 3 * j] % 3 for j in range(3)}) == 3
               for r in range(3))


def histogram():
    tests = []
    for r, s in product(H, repeat=2):
        c = WEIGHT[r * s % 9]
        if c:
            a, b = A(r), B(s)
            assert len(a) == len(b) == 9
            tests.extend(((a, b, c), (b, a, c)))
    tally = Counter()
    for p in permutations(range(1, 9)):
        sigma = (0,) + p
        if not admissible(sigma):
            continue
        total = 0
        for domain, target, c in tests:
            for subset in domain:
                if frozenset(sigma[x] for x in subset) in target:
                    total += c
        tally[total] += 1
    return tally


if __name__ == "__main__":
    result = histogram()
    print(dict(sorted(result.items())))
    if result != {-4: 1944, 2: 3024, 8: 216}:
        raise AssertionError("Unexpected histogram")
