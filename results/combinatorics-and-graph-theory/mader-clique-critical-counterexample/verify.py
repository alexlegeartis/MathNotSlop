#!/usr/bin/env python3
"""Exact replay for A finite clique-critical graph for vertex connectivity.

Python 3.10+, standard library only.  The central graph and the induced
subgraph consisting of one central vertex and its six private blocks suffice:
a biclique containing a central edge and a private vertex has a singleton
shore, and deleting all central vertices separates the private groups.
Run normally (not with -O).
"""

from itertools import combinations


def bits(s):
    return sum(1 << i for i in s)


def vertices(s):
    while s:
        low = s & -s
        yield low.bit_length() - 1
        s ^= low


def join(adj, left, right):
    """Insert all edges between disjoint vertex sets."""
    left, right = set(left), set(right)
    assert not (left & right)
    a, b = bits(left), bits(right)
    for i in left:
        adj[i] |= b
    for j in right:
        adj[j] |= a


def biclique_order(adj):
    """Enumerate all nonempty common neighborhoods, including intersections
    of any number of open neighborhoods. Each candidate right shore S is
    completed on the left by taking its full common neighborhood.
    """
    all_vertices = (1 << len(adj)) - 1
    family = {all_vertices}
    for row in adj:
        family |= {old & row for old in family}
    best = 0
    for s in family:
        if not s:
            continue
        common = all_vertices
        for v in vertices(s):
            common &= adj[v]
            if not common:
                break
        if common:
            assert not (s & common)
            best = max(best, s.bit_count() + common.bit_count())
    return best


def private_group():
    # Vertex 0 is the center of this group, with its central edges omitted.
    adj = [0] * 421
    real, y, allowed = [], [], []
    for i in range(6):
        start = 1 + 70 * i
        a = list(range(start, start + 64))
        b = list(range(start + 64, start + 70))
        if i % 3:
            real.append(a[:-1])
            join(adj, [0], a[-1:])
        else:
            real.append(a)
        join(adj, a, b)
        join(adj, [0], b[:-1])
        y.append(b[-1])
        allowed.append([w for w in a + b if not (adj[0] >> w) & 1])
    for u, v in combinations(y, 2):
        join(adj, [u], [v])
    for i in (0, 3):
        cycle = real[i] + real[i + 1] + real[i + 2]
        assert len(cycle) == 190
        for p, q in combinations(range(190), 2):
            if 64 <= q - p <= 126:
                join(adj, [cycle[p]], [cycle[q]])
    return adj, allowed


def count_independent_transversals(adj, allowed):
    """Backtrack directly over all six blocks, using only adjacency masks."""
    masks = [bits(block) for block in allowed]

    def extend(i, forbidden):
        if i == len(masks):
            return 1
        return sum(extend(i + 1, forbidden | adj[v])
                   for v in vertices(masks[i] & ~forbidden))

    return extend(0, 0)


def main():
    if not __debug__:
        raise RuntimeError("Please run without -O")
    central = [0] * 70
    join(central, range(35), range(35, 70))
    local, allowed = private_group()
    assert {v.bit_count() for v in central} == {35}
    degree = max(35 + local[0].bit_count(),
                 max(v.bit_count() for v in local[1:]))
    assert degree == 69
    print("order:", len(central) * len(local), "maximum degree:", degree)
    orders = biclique_order(central), biclique_order(local)
    print("maximum biclique orders (central, one private group):", orders)
    assert orders == (70, 70)
    count = count_independent_transversals(local, allowed)
    print("independent transversals after choosing the center:", count)
    assert count == 0


if __name__ == "__main__":
    main()
