#!/usr/bin/env python3
"""Exhaust the finite color checks in the prism-strip proof. No dependencies."""

from itertools import combinations, permutations, product


def ensure(test, witness):
    if not test:
        raise AssertionError(witness)


def ascents(colors):
    """Number of increases on a cyclic list, including its closing step."""
    return sum(a < b for a, b in zip(colors, colors[1:] + colors[:1]))


def sign(triple):
    return 2 * ascents(triple) - 3


def compatible(left, right):
    """Check the proper coloring and every surviving matching square.

    A missing position is denoted by None. A full or partial layer is a
    triangle with distinct colors on the surviving vertices.
    """
    for layer in (left, right):
        colors = [v for v in layer if v is not None]
        if len(set(colors)) != len(colors):
            return False
    live = [i for i in range(3) if None not in (left[i], right[i])]
    if any(left[i] == right[i] for i in live):
        return False
    for i, j in combinations(live, 2):
        cycle = (left[i], left[j], right[j], right[i])
        if ascents(cycle) != 2:
            return False
    return True


def check_clause():
    """Independently check all displayed finite witnesses for the clause graph."""
    names = "abcdABCRDXY"
    ports = ("XBC", "YRD", "adb")
    adj = {v: set() for v in names}
    cliques = ("abcd", "ABC", "ARD", *ports, "aA", "bB", "cC", "cR", "dD")
    for block in cliques:
        for a, b in combinations(block, 2):
            adj[a].add(b)
            adj[b].add(a)
    for v in names:
        ensure(len(adj[v]) + sum(v in p for p in ports) <= 5, v)

    def canonical(cycle):
        return min(u[i:] + u[:i] for u in (cycle, cycle[::-1]) for i in range(4))

    squares = {canonical(a + b + c + d) for a, b, c, d in permutations(names, 4)
               if b in adj[a] and c in adj[b] and d in adj[c] and a in adj[d]
               and (c not in adj[a] or d not in adj[b])}
    listed = "ABba ACca BCcb ARca ADda DRcd ABXC ADYR ACcR".split()
    ensure(squares == {canonical(s) for s in listed}, squares)

    def inspect(colors):
        for v in colors:
            ensure(all(colors[v] != colors.get(w) for w in adj[v]), (v, colors))
        for square in squares:
            if all(v in colors for v in square):
                ensure(ascents(tuple(colors[v] for v in square)) == 2, square)
        return tuple(sign(tuple(colors[v] for v in t)) for t in ports
                     if all(v in colors for v in t))

    realized = set()
    colorings = []
    for a, b, c, d in permutations(range(4)):
        row = [a, b, c, d] + [(x + 1) % 4 for x in (a, b, c, c, d, a, a)]
        colors = dict(zip(names, row))
        colorings.append(colors)
        realized.add(inspect(colors))
    ensure(realized == {t for t in product((-1, 1), repeat=3) if len(set(t)) > 1},
           realized)
    exceptions = {"c": "3212313022", "A": "3210133102"}
    for deleted in names:
        patterns = {inspect({u: color for u, color in row.items() if u != deleted})
                    for row in colorings}
        if deleted in exceptions:
            cols = dict(zip(names.replace(deleted, ""), map(int, exceptions[deleted])))
            ensure(inspect(cols) == (1, 1, 1), deleted)
            patterns.add(inspect(cols))
            patterns.add(inspect({v: 3 - color for v, color in cols.items()}))
        size = sum(deleted not in p for p in ports)
        ensure(patterns == set(product((-1, 1), repeat=size)), (deleted, patterns))
    print("Verified all nine nonclique squares and all eleven clause-graph deletions.")


def main():
    states = list(permutations(range(4), 3))
    neighbors = {a: {b for b in states if compatible(a, b)} for a in states}
    ensure(neighbors[(0, 1, 2)] == {
        (1, 2, 0), (1, 2, 3), (1, 3, 0), (2, 0, 1),
        (2, 3, 0), (2, 3, 1), (3, 0, 1),
    }, "neighbors of 012")
    for s in (-1, 1):
        ensure(sum(sign(a) == s for a in states) == 12, s)
    for a in states:
        ensure(len(neighbors[a]) == 7, a)
        for b in states:
            ensure((b in neighbors[a]) == (a in neighbors[b]), (a, b))
            if sign(a) == sign(b):
                ensure(bool(neighbors[a] & neighbors[b]), (a, b))
            else:
                ensure(b not in neighbors[a], (a, b))

    partial = {a[:i] + (None,) + a[i + 1:] for a in states for i in range(3)}
    ensure(len(partial) == 36, "number of incomplete layers")
    for a in partial:
        for s in (-1, 1):
            ensure(any(sign(b) == s and compatible(a, b) and compatible(b, a)
                       for b in states), (a, s))

    # Coherent face orders abc, acd, adb, bdc on an oriented tetrahedron.
    realized = {(sign((a, b, c)), sign((a, c, d)), sign((a, d, b)),
                 sign((b, d, c))) for a, b, c, d in permutations(range(4))}
    balanced = {t for t in product((-1, 1), repeat=4) if sum(t) == 0}
    ensure(realized == balanced, realized)

    # Ordinary proper coloring, without the side-square requirement.
    for a, b in product(states, repeat=2):
        ensure(any(all(m[i] not in (a[i], b[i]) for i in range(3))
                   for m in states), (a, b))
    print("Verified 24 full states, 36 partial states and 6 balanced face patterns.")


if __name__ == "__main__":
    main()
    check_clause()
