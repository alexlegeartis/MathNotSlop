#!/usr/bin/env python3
"""Exact check for the counterexample to Kelmans, Problem 3.3.

Python 3.10+ and its standard library. Run without -O.
"""

from itertools import combinations


EDGES = (
    (0, 1), (0, 2), (0, 8), (1, 7), (1, 13), (2, 10), (2, 16),
    (3, 5), (3, 8), (3, 13), (4, 6), (4, 7), (4, 9), (5, 12),
    (5, 17), (6, 10), (6, 14), (7, 12), (8, 14), (9, 11), (9, 16),
    (10, 11), (11, 12), (13, 15), (14, 17), (15, 16), (15, 17),
)
PATH = (1, 0, 8)
EDGE = (14, 17)
VERTICES = frozenset(range(18))


def adjacency(edges):
    g = {v: set() for v in VERTICES}
    for a, b in edges:
        assert a != b and b not in g[a]
        g[a].add(b)
        g[b].add(a)
    return g


def reachable(adj, keep):
    seen, stack = set(), [min(keep)]
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            stack.extend((adj[v] & keep) - seen)
    return seen


def main():
    if not __debug__:
        raise RuntimeError("Please run without -O")
    adj = adjacency(EDGES)
    assert all(len(neighbors) == 3 for neighbors in adj.values())
    for size in range(3):
        for deleted in combinations(VERTICES, size):
            keep = VERTICES - set(deleted)
            assert reachable(adj, keep) == keep
    print("Order 18; cubic; vertex-connectivity 3.")

    for a, b in combinations(VERTICES, 2):
        common = adj[a] & adj[b]
        assert len(common) <= 1  # no four-cycle
        assert not (b in adj[a] and common)  # no triangle

    mins = [min(3*k - 2*sum(b in adj[a] for a, b in combinations(s, 2))
                for s in combinations(VERTICES, k))
            for k in range(3, 10)]
    assert mins == [5, 6, 5, 6, 5, 6, 5]
    print("Minimum cut sizes for shore sizes 3 through 9:", *mins)
    a = (4, 6, 10, 11, 9)
    b = (3, 5, 17, 15, 13)
    for c in (a, b):
        assert all(c[(i+1) % len(c)] in adj[c[i]] for i in range(len(c)))
    assert set(a).isdisjoint(b)
    assert sum(len(adj[v] - set(a)) for v in a) == 5
    print("Girth 5; cyclic edge-connectivity 5.")

    p, q, r = PATH
    assert p in adj[q] and r in adj[q]
    u, v = EDGE
    assert v in adj[u] and {u, v}.isdisjoint(PATH)
    adj[u].remove(v)
    adj[v].remove(u)
    keep = VERTICES - set(PATH)
    triples = {frozenset((i, j, k)) for j in keep
               for i, k in combinations(adj[j] & keep, 2)}
    covers = 0
    for five in combinations(triples, 5):
        if len(set().union(*five)) == len(keep):
            covers += 1
    assert covers == 0
    print("After deleting path 1-0-8 and edge 14-17, number of P3-factors:", covers)


if __name__ == "__main__":
    main()
