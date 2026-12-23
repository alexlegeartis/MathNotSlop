#!/usr/bin/env python3
"""Verify the dimension-nine exclusion. Python 3 standard library only."""
import hashlib
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import sys

@lru_cache(None)
def key(tree):
    return (1 + sum(key(c)[0] for c in tree), tuple(key(c) for c in tree))

def normal(children):
    return tuple(sorted(children, key=key))

def add_leaf(tree):
    yield normal(tree + ((),))
    for j, child in enumerate(tree):
        for enlarged in add_leaf(child):
            yield normal(tree[:j] + (enlarged,) + tree[j+1:])

def parent_indices(tree):
    p = [-1]
    def visit(branches, j):
        for t in branches:
            i = len(p)
            p.append(j)
            visit(t, i)
    visit(tree, 0)
    return p

def matrix(p, w):
    basis = [[int(j == i) - int(j == 0) for j in range(len(p))]
             for i in range(1, len(p))]
    return [[sum(w[i-1] * (2*a[i]*b[i] - a[i]*b[p[i]] - a[p[i]]*b[i])
                 for i in range(1, len(p))) for b in basis] for a in basis]

def positive_definite(matrix):
    a = [list(map(Fraction, row)) for row in matrix]
    n = len(a)
    for k in range(n):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1, n):
            for j in range(k+1, n):
                a[i][j] -= a[i][k] * a[k][j] / pivot
    return True

def insist(condition, message):
    if not condition:
        raise ValueError(message)

def verify(data):
    sh = hashlib.sha256(data.strip().encode("ascii")).hexdigest()
    insist(sh == "565ca9c7043d7c25b367c4adafce591684946b64a44243413f78d3f10c6f1224",
           "unexpected certificate data")
    rows = [tuple(map(int, row.split())) for row in data.splitlines() if row.strip()]
    ts = {()}
    counts = [len(ts)]
    for _ in range(9):
        ts = {u for t in ts for u in add_leaf(t)}
        counts.append(len(ts))
    insist(counts == [1,1,2,4,9,20,48,115,286,719], "rooted tree count mismatch")
    insist(len(ts) == len(rows), "must supply exactly one row for each tree")
    for j, (t, w) in enumerate(zip(sorted(ts, key=key), rows)):
        insist(len(w) == 9 and all(a >= 0 for a in w), f"bad weights in row {j+1}")
        p = parent_indices(t)
        insist(len(p) == 10 and all(0 <= p[i] < i for i in range(1,10)),
               "invalid rooted tree")
        insist(positive_definite(matrix(p, w)), f"non-positive certificate in row {j+1}")
    print("Rooted tree counts:", *counts)
    print("All 719 integer certificates are positive definite.")

if __name__ == "__main__":
    data = (Path(sys.argv[1]).read_text() if len(sys.argv) > 1 else sys.stdin.read())
    verify(data)
