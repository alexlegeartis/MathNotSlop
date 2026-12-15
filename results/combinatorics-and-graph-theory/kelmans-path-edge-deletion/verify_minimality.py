#!/usr/bin/env python3
"""Exhaust all twelve-vertex cubic graphs of girth at least five.

The fixed radius-two tree about vertex 0 is forced in every such graph,
up to labeling. No isomorphism elimination or external data is required.
"""

from functools import lru_cache
from itertools import combinations


N = 12
V = tuple(range(N))
FIXED = ((0, 1), (0, 2), (0, 3), (1, 4), (1, 5),
         (2, 6), (2, 7), (3, 8), (3, 9))


def completions():
    adj = [set() for _ in V]

    def add(x, y):
        adj[x].add(y)
        adj[y].add(x)

    def remove(x, y):
        adj[x].remove(y)
        adj[y].remove(x)

    def permitted(x, y):
        if y in adj[x] or adj[x] & adj[y]:
            return False
        return not any(adj[w] & adj[y] for w in adj[x])

    for x, y in FIXED:
        add(x, y)

    def extend(x):
        if x == N:
            yield tuple(frozenset(row) for row in adj)
            return
        needed = 3 - len(adj[x])
        available = [y for y in range(x+1, N)
                     if len(adj[y]) < 3 and permitted(x, y)]
        for block in combinations(available, needed):
            added = []
            for y in block:
                if not permitted(x, y):
                    break
                add(x, y)
                added.append(y)
            else:
                yield from extend(x+1)
            for y in added:
                remove(x, y)

    yield from extend(4)


def factor(adj, deletion, edge):
    remaining = frozenset(V) - deletion
    excluded = frozenset(edge)
    triples = {frozenset((x, y, z)) for x in remaining
               for y, z in combinations(adj[x] & remaining, 2)
               if excluded != {x, y} and excluded != {x, z}}

    @lru_cache(maxsize=None)
    def cover(unused):
        if not unused:
            return True
        x = min(unused)
        return any(cover(unused - t) for t in triples if x in t and t <= unused)

    return cover(remaining)


def main():
    if not __debug__:
        raise RuntimeError("Please run without -O")
    count = cases = 0
    for adj in completions():
        count += 1
        assert all(len(row) == 3 for row in adj)
        edges = tuple((a, b) for a in V for b in adj[a] if a < b)
        for x in V:
            for a, b in combinations(adj[x], 2):
                path = frozenset((a, x, b))
                for edge in edges:
                    if x in edge and (a in edge or b in edge):
                        continue
                    assert factor(adj, path, edge), (adj, path, edge)
                    cases += 1
    assert count == 136
    assert cases == 78336
    print("Twelve-vertex completions:", count)
    print("Path and edge choices:", cases)
    print("Failures: 0")


if __name__ == "__main__":
    main()
