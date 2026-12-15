#!/usr/bin/env python3
"""Szilassi's quadrilateral tori: exact integer verification. Run python3 verify.py."""
from functools import lru_cache
from itertools import combinations, permutations

if not __debug__:
    raise RuntimeError("Use Python without -O: the certificate uses assertions.")

# Integer homogeneous coordinates; the fourth entry is a positive denominator.
TEN = [(1,0,0,3), (0,1,0,1), (0,0,1,5), (0,0,0,4), (-1,-1,0,4),
       (-2,-3,-1,2), (-2,-3,1,16), (-3,-4,1,28), (18,-1,-1,12), (14,0,1,19)]
ELEVEN = [(1,0,0,3), (0,1,0,3), (0,0,-1,6), (0,0,0,4), (-1,3,0,10),
          (-3,7,2,12), (-9,21,7,26), (-15,33,14,10), (-17,37,16,12),
          (-54,134,52,84), (18,0,-5,32)]

PERM = [(p, (-1)**sum(p[i] > p[j] for i,j in combinations(range(4),2)))
        for p in permutations(range(4))]


def det(a,b,c,d):
    return sum(s*a[i]*b[j]*c[k]*d[l] for (i,j,k,l),s in PERM)


def check(P, diagonals):
    n = len(P)
    assert all(w > 0 for a,b,c,w in P)
    V = range(n)
    F = [(i,(i+1)%n,(i+4)%n,(i+3)%n) for i in V]

    @lru_cache(None)
    def orient(a,b,c,d):
        return det(P[a],P[b],P[c],P[d])

    # All coplanar quadruples, including those that define the desired faces.
    flat = {frozenset(c) for c in combinations(V,4) if not orient(*c)}
    assert len(flat) == n and flat == set(map(frozenset,F))
    assert all(any(orient(*c,d) for d in V) for c in combinations(V,3))

    # The two other corners are strictly across the indicated diagonal.
    T = []
    for i,f in enumerate(F):
        j = int(diagonals[i])
        assert j in (0,1)
        a,b,c,d = f[j:]+f[:j]
        z = next(k for k in V if k not in f)
        assert orient(a,c,b,z)*orient(a,c,d,z) < 0
        T.extend([(a,b,c), (a,c,d)])

    # For each triangle pair add weak separators through triples of points.
    # The sum must be strict on all vertices outside the common face.
    pairs = 0
    for A,B in combinations(T,2):
        S = set(A)|set(B)
        S.add(next(k for k in V if k not in S))
        values = [0]*6
        for C in combinations(sorted(S),3):
            for sign in (-1,1):
                v = [sign*orient(*C,j) for j in A] + [-sign*orient(*C,j) for j in B]
                if min(v) >= 0:
                    values = [x+y for x,y in zip(values,v)]
        common = set(A)&set(B)
        assert all(h == 0 if j in common else h > 0 for j,h in zip(A+B,values))
        pairs += 1
    assert pairs == n*(2*n-1)
    print(f"{n} quadrilaterals: {len(flat)} flat quadruples, {pairs} triangle pairs certified")


if __name__ == "__main__":
    check(TEN, "1100000110")
    check(ELEVEN, "01110110110")
