"""Exact certificate for Theorem 1 in dimension three. Run: python3 check.py

Weights are doubled. Coverage is periodic, but rigidity is checked on
actual integer translates, not just in the finite quotient.
"""
from itertools import product


def triples(text):
    return [tuple(map(int, word)) for word in text.split()]


origin = (0, 0, 0)
half = set(triples("012 020 032 102 121 123 201 203 210 222 230 302 320 322"))
cycle = triples("012 102 201 210 121")
other = triples("020 032 123 203 222 230 302 320 322")
neighbor = triples("121 121 012 102 121 121 201 210 412")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def residue(v):
    return tuple(t % 4 for t in v)


def weight(v):
    r = residue(v)
    return 2 if r == origin else int(r in half)


def check_overlap(u, v):
    # No reduction modulo four here: the cycle must close in Z^3.
    require(max(abs(a - b) for a, b in zip(u, v)) == 1, (u, v))
    require(weight(u) == weight(v) == 1, (u, v))


def check():
    require(len(half) == 14 and origin not in half, "support size")
    require(all(len(v) == 3 and v == residue(v) for v in half), "residues")

    table = []
    for i in range(4):
        row = []
        for j in range(4):
            c = [sum(weight((i-p, j-q, k)) for p, q in product(range(2), repeat=2))
                 for k in range(4)]
            row.append("".join(map(str, c)))
        table.append(" ".join(row))
    require(table == [
        "2020 2020 2020 2020",
        "2020 2020 1111 1111",
        "1111 1111 1111 1111",
        "1111 1111 2020 2020",
    ], table)

    single = double = 0
    for v in product(range(4), repeat=3):
        weights = [weight(tuple(a-b for a, b in zip(v, offset)))
                   for offset in product(range(2), repeat=3)]
        positive = sorted(w for w in weights if w)
        require(positive in ([2], [1, 1]), (v, positive))
        single += positive == [2]
        double += positive == [1, 1]
    require((single, double) == (8, 56), (single, double))

    require(len(cycle) == len(set(cycle)) == 5, "five distinct vertices")
    require(set(cycle) <= half and set(other) == half - set(cycle), "partition")
    for u, v in zip(cycle, cycle[1:] + cycle[:1]):
        check_overlap(u, v)
    require(len(other) == len(neighbor) == 9, "nine remaining vertices")
    for u, v in zip(other, neighbor):
        require(residue(v) in cycle, ("not a translated cycle vertex", v))
        check_overlap(u, v)
    print("All 64 cells: 8 single and 56 double. Verified a closed 5-cycle in Z^3")
    print("and direct overlaps with its translates for all 9 remaining classes.")


if __name__ == "__main__":
    check()
