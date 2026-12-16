#!/usr/bin/env python3
"""Dependency-free forward RUP checker for the two mixed cup-cap formulas."""
import lzma
import sys
from verify_upper import formula


def replay(variables, clauses, proof):
    """Check each learned clause via unit propagation under its negation."""
    unit = []
    watched = [[] for _ in range(2*variables+1)]
    values = [0] * (variables+1)

    def add(literals):
        row = list(dict.fromkeys(literals))
        if len(row) == 1:
            unit.append(row[0])
        elif len(row) > 1:
            watched[row[0]].append(row)
            watched[row[1]].append(row)

    def value(lit):
        return values[lit] if lit > 0 else -values[-lit]

    def conflict(assumptions):
        Q = []

        def put(lit):
            old = value(lit)
            if old == 0:
                values[abs(lit)] = 1 if lit > 0 else -1
                Q.append(lit)
            return old >= 0

        try:
            for lit in unit:
                if not put(lit):
                    return True
            for lit in assumptions:
                if not put(lit):
                    return True
            for true_literal in Q:
                f = -true_literal
                W = watched[f]
                i = 0
                while i < len(W):
                    row = W[i]
                    if row[0] != f:
                        assert row[1] == f
                        row[0], row[1] = row[1], row[0]
                    other = row[1]
                    if value(other) > 0:
                        i += 1
                        continue
                    for j in range(2, len(row)):
                        if value(row[j]) >= 0:
                            row[0], row[j] = row[j], row[0]
                            W[i] = W[-1]
                            W.pop()
                            watched[row[0]].append(row)
                            break
                    else:
                        if not put(other):
                            return True
                        i += 1
            return False
        finally:
            for lit in Q:
                values[abs(lit)] = 0

    for row in clauses:
        if not row:
            return 0
        add(row)
    for q, line in enumerate(proof.splitlines(), 1):
        z = list(map(int, line.split()))
        assert z and z[-1] == 0
        row = z[:-1]
        assert all(0 < abs(i) <= variables for i in row)
        assert conflict(-i for i in row), ("not RUP", q, row)
        if not row:
            if q != len(proof.splitlines()):
                raise AssertionError("expected terminal empty clause")
            return q
        add(row)
    raise AssertionError("no empty clause")


if __name__ == "__main__":
    n, k, l = map(int, sys.argv[1:4])
    with lzma.open(sys.argv[4], "rt", encoding="ascii") as f:
        proof = f.read()
    nv, cnf = formula(n, k, l)
    print((n, k, l), replay(nv, cnf, proof), "RUP steps: VERIFIED")

