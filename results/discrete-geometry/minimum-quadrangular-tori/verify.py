#!/usr/bin/env python3
"""Independent finite check: no acoptic quadrangular torus on 7 or 8 vertices.

Only necessary conditions are used. No coordinates or tolerances are needed.
The proof in note.tex does not depend on this program.
"""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O; the certificate uses assertions.")


def arcs(f):
    return set(zip(f, f[1:] + f[:1]))


def maps(n):
    """All oriented gluings, allowing two faces to share two isolated vertices.

    Label a first face 0123. Across the lexicographically first unpaired
    directed edge, add the face traversing that edge the other way.
    Assign labels to new vertices in order of first appearance. The dual
    graph of a connected closed surface is connected. Hence in a valid
    map this procedure reaches every face and never stalls.
    """
    def visit(F, E, N):
        # N is the number of vertex labels already in use.
        boundary = [(a,b) for a,b in E if (b,a) not in E]
        if not boundary:
            if len(F) == n and N == n and all(
                sum(v in f for f in F) >= 3 for v in range(n)
            ):
                yield F
            return
        if len(boundary) > 4*(n-len(F)):
            return
        a,b = min(boundary)
        for x in range(min(n, N+1)):
            for y in range(min(n, max(N, x+1)+1)):
                g = (b,a,x,y)
                if len(set(g)) != 4 or E & arcs(g):
                    continue
                if any(len(set(f) & set(g)) >= 3 for f in F):
                    continue
                yield from visit(F+[g], E | arcs(g), max(N, x+1, y+1))

    first = (0,1,2,3)
    yield from visit([first], arcs(first), 4)


def shapes(F):
    """A shape is None (convex) or its reflex vertex label.

    The open internal diagonals cannot be edges or internal diagonals of
    other faces. Nor can two neighbors be reflex at a common endpoint.
    """
    def visit(T, used, reflex):
        if len(T) == len(F):
            yield T
            return
        f = F[len(T)]
        diagonals = {frozenset(f[j::2]) for j in (0,1)}
        for r in (None,) + f:
            R = reflex if r is None else reflex | {r}
            if len(R) > len(F)-4:
                continue
            if r is not None and any(
                s == r and len(set(g) & set(f)) == 2
                for g,s in zip(F,T)
            ):
                # If the common pair is a diagonal instead of an edge,
                # it would be internal in each face having that diagonal,
                # since it contains the reflex corner.
                continue
            internal = {d for d in diagonals if r is None or r in d}
            if not internal & used:
                yield from visit(T+[r], used | internal, R)

    edges = {frozenset(e) for f in F for e in arcs(f)}
    yield from visit([], edges, set())


def plane_test(F,T):
    # For each face independently enumerate possible side signs. An outside
    # vertex may lie in its plane unless it belongs to a neighboring face.
    signs = [dict(zip(f,(1,-1,1,-1))) if r is None else
             {v:(-1 if v == r else 1) for v in f} for f,r in zip(F,T)]
    for f in F:
        mandatory = set()
        rev = {(b,a) for a,b in arcs(f)}
        for g in F:
            if rev & arcs(g):
                mandatory.update(g)
        outside = sorted(set(range(len(F))) - set(f))
        choices = [(-1,1) if v in mandatory else (-1,0,1) for v in outside]
        for values in product(*choices):
            z = dict(zip(outside,values))
            for s in signs:
                products = {z.get(v,0)*s[v] for v in s} - {0}
                if len(products) == 1:
                    break  # Signed plane values cannot sum to zero.
            else:
                break
        else:
            return False
    return True


def main():
    for n in (7,8):
        count = Counter()
        for F in maps(n):
            count["maps"] += 1
            for T in shapes(F):
                count["shapes"] += 1
                if plane_test(F,T):
                    raise AssertionError((F,T))
        print(n, dict(count))
        assert count["maps"] == (0 if n == 7 else 11)
        assert count["shapes"] == (0 if n == 7 else 5288)
    print("All possible gluings and shape assignments excluded.")


if __name__ == "__main__":
    main()
