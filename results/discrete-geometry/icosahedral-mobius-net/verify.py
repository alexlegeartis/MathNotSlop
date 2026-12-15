#!/usr/bin/env python3
"""Exact check of the 21- and 27-gons and the complete strict-star upper bound.

Run: python3 verify.py (Python 3.9 or later, no dependencies).  No floating point.
Node names are flags of the underlying icosahedron; a,b denote indices 10,11.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O; the certificate uses assertions.")

# (a,b) represents a + b*phi, where phi^2 = phi+1.
def add(*xs):
    return sum(a for a, b in xs), sum(b for a, b in xs)

def mul(x, y):
    a,b = x
    c,d = y
    return a*c+b*d, a*d+b*c+b*d

def sign(x):
    # 2*x = A + B*sqrt(5).  Square only to compare opposite signs.
    a,b = x
    A,B = 2*a+b, b
    if A*B >= 0:
        return (A+B > 0) - (A+B < 0)
    return (1 if A > 0 else -1) * (1 if A*A > 5*B*B else -1)

def vec(*xyz):
    return tuple((x,0) for x in xyz)

def plus(*xs):
    return tuple(add(*z) for z in zip(*xs))

def dot(x, y):
    return add(*(mul(a,b) for a,b in zip(x,y)))

def cross(x, y):
    return tuple(add(mul(x[i], y[j]), mul((-1,0), mul(x[j], y[i])))
                 for i,j in ((1,2),(2,0),(0,1)))

def det(x, y, z):
    return dot(x, cross(y,z))

# A flag is named by the sorted indices of one vertex, edge or triangular face.
V = []
for k,s,t in product(range(3),(-1,1),(-1,1)):
    x = [(0,0), (s,0), (0,t)]
    V.append(tuple(x[k:]+x[:k]))
def is_flag(I):
    return all(dot(V[i],V[j]) == (0,1) for i,j in combinations(I,2))

flags = [I for r in (1,2,3) for I in combinations(range(12),r) if is_flag(I)]
assert Counter(map(len, flags)) == {1:12, 2:30, 3:20}
nodes = range(len(flags))
X = [plus(*(V[j] for j in I)) for I in flags]
J = [[j for j in nodes if set(flags[j]) < set(flags[i])
      or set(flags[j]) > set(flags[i])] for i in nodes]
assert Counter(map(len,J)) == {10:12, 4:30, 6:20}
name = {''.join(format(j,'x') for j in I):i for i,I in enumerate(flags)}

@lru_cache(None)
def turn(i,j,k):
    return int(det(X[i],X[j],X[k]) != (0,0))

def check_polygon(labels, pole, sides, center=None):
    C = [name[a] for a in labels.split()]
    assert len(set(C)) == len(C)
    assert all(sign(dot(pole, X[i])) > 0 for i in C)
    triples = [(C[t-2],C[t-1],C[t]) for t in range(len(C))]
    assert all(k in J[j] for i,j,k in triples)
    assert sum(turn(i,j,k) for i,j,k in triples) == sides
    # Two consecutive corners suffice to generate the full reflection group.
    assert any(turn(i,j,k) and turn(j,k,C[(t+1)%len(C)])
               for t,(i,j,k) in enumerate(triples))
    if center:
        assert sign(dot(pole,center)) > 0
        assert all(sign(det(center,X[j],X[k])) > 0 for i,j,k in triples)
    print(sides, "corners;", len(C), "elementary arcs")

check_polygon("27 279 29 9 09 069 06 0 046 04 4 48 48a 8a 8 58 258 5 25 257 2",
              vec(-1,0,-3),21,vec(-1,-1,-5))
check_polygon("2 02 028 08 8 28 258 58 58a 8a 48a 48 048 04 4 14 14a 4a a 1a "
              "13a 3a 3 35 35a 5a 5 57 257 25", vec(-8,2,-1),27)

# Enumerate sign cells of all 31 equators in pole space.  Perturb each
# intersection q in both tangent directions along each incident equator,
# then infinitesimally off that equator to either side.
def masks():
    result = set()
    dots = [[sign(dot(x,y)) for y in X] for x in X]
    for i,j in product(nodes,repeat=2):
        q = cross(X[i], X[j])
        if q == vec(0,0,0):
            continue
        t = cross(q,X[i])
        s = [sign(dot(q,y)) for y in X]
        v = [sign(dot(t,y)) for y in X]
        for a,b in product((-1,1),repeat=2):
            signs = tuple(s[k] or a*v[k] or b*dots[i][k] for k in nodes)
            assert 0 not in signs and signs.count(1)==31
            result.add(frozenset(k for k in nodes if signs[k] > 0))
    return result

H = masks()
flag = {name['0'],name['02'],name['028']}
q = plus(*(X[i] for i in flag))
A = [S for S in H if flag <= S]
assert (len(H),len(A)) == (480,180)

# Orient by an interior ray q.  Break at the positive half-ray in q-perp
# towards the projection of (2,3,7): exactly one negative-to-positive
# transition appears in a positively oriented one-turn circuit.
a = cross(q,vec(2,3,7))
sg = [sign(dot(a,y)) for y in X]
assert 0 not in sg
cut = []
forward = [[] for _ in nodes]
for i in nodes:
    for j in J[i]:
        orientation = sign(det(q,X[i],X[j]))
        assert orientation
        if orientation > 0:
            if sg[i] < 0 < sg[j]:
                cut.append((i,j))
            else:
                forward[i].append(j)
assert len(cut)==15
# Check that deletion of the cut really gives a directed acyclic graph.
rest = set(nodes)
while rest:
    sinks = {i for i in rest if rest.isdisjoint(forward[i])}
    assert sinks
    rest -= sinks

def upper(S):
    best = 0
    for u,v in cut:
        if u not in S or v not in S:
            continue
        @lru_cache(None)
        def solve(i,j):
            if j == u:
                return turn(i,u,v)
            return max((turn(i,j,k)+solve(j,k) for k in forward[j] if k in S),
                       default=-1000)
        best = max(best, solve(u,v))
    return best

hist = Counter(upper(S) for S in A)
print("pole cells:",len(H),"; retained:",len(A),"; cut arcs:",len(cut))
print("maximum turns : number of retained cells", sorted(hist.items()))
assert max(hist)==21 and hist[21]==6
