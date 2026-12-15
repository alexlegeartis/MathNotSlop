#!/usr/bin/env python3
"""Exact checks for a torus with eleven convex quadrilateral faces."""
from itertools import combinations, permutations
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O; all certificate tests are assertions.")

# Rows (a,b,c,w) represent (a/w,b/w,c/w).
P = [(108,7,14,10), (-13,15,1,9), (0,1,0,2), (-1,1,1,2),
     (0,0,1,1), (-1,0,1,3), (0,0,0,3), (-13,-1,1,1),
     (-5,-1,1,3), (-11,-3,7,5), (1,0,0,1)]
F = [(10,0,1,2), (10,2,3,4), (10,4,5,6), (10,6,7,8),
     (10,8,9,0), (1,0,9,7), (2,1,7,6), (3,2,6,5),
     (4,3,7,9), (7,3,5,8), (5,4,9,8)]
V = range(len(P))


def rotations(f):
    return [f[i:]+f[:i] for i in range(len(f))]


def check_map():
    assert all(len(set(f)) == 4 and set(f) <= set(V) for f in F)
    darts = [(a,b) for f in F for a,b,c,d in rotations(f)]
    assert len(darts) == len(set(darts)) == 44
    assert all((b,a) in darts for a,b in darts)
    edges = {frozenset(e) for e in darts}
    assert len(edges) == 22 and len(P)-len(edges)+len(F) == 0
    for f,g in combinations(F,2):
        common = set(f) & set(g)
        if len(common) >= 2:
            assert len(common) == 2
            for h in (f,g):
                assert any({a,b} == common for a,b,c,d in rotations(h))
    seen = {0}
    for _ in V:
        seen |= {b for a,b in darts if a in seen}
    assert seen == set(V)

    # At each vertex the link must be a single directed cycle.
    degrees = []
    for x in V:
        nxt = {a:c for f in F for a,b,c,d in rotations(f) if b == x}
        i = start = min(nxt)
        cycle = set()
        while i not in cycle:
            cycle.add(i)
            i = nxt[i]
        assert i == start and cycle == set(nxt) and len(cycle) >= 3
        degrees.append(len(cycle))
    assert degrees == [3,3,4,4,4,4,4,5,4,4,5]
    print("11 vertices, 22 edges, 11 faces; oriented cycles, no overarching pairs")


L = [(1,2,-8,-1), (-1,-2,-1,1), (0,1,0,0), (0,-1,-1,0),
     (1,-10,-2,-1), (-1,10,17,-20), (-1,0,-13,0), (1,0,1,0),
     (1,-13,-14,14), (1,-4,13,-4), (-2,8,1,-1)]
W = [(290,1,14,203), (1,1,1,1), (1,1,1,1), (8,2,1,1),
     (208,91,21,4), (13,32,116,377), (16,1,1,8), (1,1,1,1),
     (8,2,1,1), (1,2,4,3), (4,8,1,3)]
S = [set(), {5,6,7,8,9}, {0,1,2,3}, set(), set(), set(), set(),
     {0,4,10}, {2,5,6,8,10}, {0,4,9}, {1,2,3,7}]


def dot(h,j):
    return sum(a*b for a,b in zip(h,P[j]))


def check_tables():
    for i,(a,b,c,d) in enumerate(F):
        r,s,t,u = W[i]
        assert min(W[i]) > 0
        for k in range(4):
            assert r*P[a][k]+t*P[c][k] == s*P[b][k]+u*P[d][k]
        assert {j for j in V if dot(L[i],j) == 0} == set(F[i])
        assert {j for j in V if dot(L[i],j) > 0} == S[i]

    def separates(i,j):
        return len({v in S[i] for v in F[j] if v not in F[i]}) == 1

    extra = {(2,9):(3,-3,0,1), (7,10):(1,2,-2,1)}
    assert {(i,j) for i,j in combinations(V,2)
            if not separates(i,j) and not separates(j,i)} == set(extra)
    for (i,j),h in extra.items():
        assert set(F[i]) & set(F[j]) == {5}
        assert dot(h,5) == 0
        assert all(dot(h,v) > 0 for v in F[i] if v != 5)
        assert all(dot(h,v) < 0 for v in F[j] if v != 5)
    print("Sign and weight tables verified; 53+2 pairs separated")


PERM = [(p, (-1)**sum(p[i] > p[j] for i,j in combinations(range(4),2)))
        for p in permutations(range(4))]


@lru_cache(None)
def det(a,b,c,d):
    return sum(s*P[a][i]*P[b][j]*P[c][k]*P[d][l] for (i,j,k,l),s in PERM)


def check_geometry():
    assert all(w > 0 for a,b,c,w in P)
    flat = {frozenset(c) for c in combinations(V,4) if not det(*c)}
    assert len(flat) == 11 and flat == set(map(frozenset,F))
    assert all(any(det(*c,d) for d in V) for c in combinations(V,3))
    T = []
    for f in F:
        z = next(k for k in V if k not in f)
        for a,b,c,d in rotations(f)[:2]:
            assert det(a,c,b,z)*det(a,c,d,z) < 0
        a,b,c,d = f
        T.extend([(a,b,c), (a,c,d)])
    print("11 strictly convex planar quadrilaterals in distinct planes")

    pairs = 0
    for A,B in combinations(T,2):
        S = set(A)|set(B)
        S.add(next(k for k in V if k not in S))
        totals = [0]*6
        for C in combinations(sorted(S),3):
            for sign in (-1,1):
                v = [sign*det(*C,j) for j in A] + [-sign*det(*C,j) for j in B]
                if min(v) >= 0:
                    totals = [x+y for x,y in zip(totals,v)]
        common = set(A)&set(B)
        assert all(h == 0 if j in common else h > 0 for j,h in zip(A+B,totals))
        pairs += 1
    assert pairs == 231
    print("All 231 pairs of triangles meet exactly as prescribed")


if __name__ == "__main__":
    check_map()
    check_tables()
    check_geometry()
