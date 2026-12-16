#!/usr/bin/env python3
"""Generate a DIMACS obstruction to an open k-cup and an ordinary l-cap.

Usage: python3 verify.py N k l > formula.cnf
The two archived RUP traces are for (16,4,5) and (32,4,6).
"""
from itertools import combinations as subsets
import sys


def formula(n, k, l):
    points = range(n)
    orient = {t: j for j, t in enumerate(subsets(points, 3), 1)}
    next_id = len(orient)

    def variable():
        nonlocal next_id
        next_id += 1
        return next_id

    clauses = []

    def add(*row):
        clauses.append(row)

    # The signs of second divided differences on a quadruple, in
    # lexicographic order, change at most once.
    for a, b, c, d in subsets(points, 4):
        seq = [orient[a, b, c], orient[a, b, d],
               orient[a, c, d], orient[b, c, d]]
        for x, y, z in subsets(seq, 3):
            add(x, -y, z)
            add(-x, y, -z)

    edge = {}
    path = {}
    for a, b in subsets(points, 2):
        u = variable()
        edge[a, b] = u
        signs = [orient[a, d, b] for d in range(a + 1, b)]
        for x in signs:
            add(-u, x)
        add(u, *(-x for x in signs))
        for t in range(3, k):
            path[0, t, a, b] = variable()
        for t in range(3, l):
            path[1, t, a, b] = variable()
        path[0, 2, a, b] = u

    # Path type 0 is an open cup; path type 1 is an ordinary cap.
    for a, b, c in subsets(points, 3):
        z = orient[a, b, c]
        for kind, target in [(0, k), (1, l)]:
            for t in range(3, target + 1):
                row = [-z, -edge[b, c]] if kind == 0 else [z]
                if not (kind == 1 and t == 3):
                    row.append(-path[kind, t-1, a, b])
                if t < target:
                    row.append(path[kind, t, b, c])
                add(*row)
    return next_id, clauses


if __name__ == "__main__":
    n, k, l = map(int, sys.argv[1:])
    assert n >= 4 and min(k, l) >= 3
    variables, clauses = formula(n, k, l)
    sys.stdout.write(f"p cnf {variables} {len(clauses)}\n")
    sys.stdout.write("".join(" ".join(map(str, row)) + " 0\n" for row in clauses))

