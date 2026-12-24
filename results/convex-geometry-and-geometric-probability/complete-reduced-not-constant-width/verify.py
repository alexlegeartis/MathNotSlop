from itertools import combinations
from fractions import Fraction

P = [(2,1,-2),(1,2,2),(2,-1,2),(-2,2,-2),(-2,1,2),(0,-1,-2)]
N = [(6,2,1),(4,16,-3),(2,-2,-1),(0,0,-1),(0,0,1),
     (-4,12,3),(-2,-4,1),(-6,-4,-1)]
facets = [(0,1,2),(0,1,3),(0,2,5),(0,3,5),(1,2,4),
          (1,3,4),(2,4,5),(3,4,5)]
pairs = [(3,4),(2,5),(3,4),(2,5),(0,1),(0,1)]
U = [(9,4,1),(2,7,-1),(3,-4,-1),(-2,5,1),(-9,-5,-1),(-3,-7,1)]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],
            a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])

assert dot(sub(P[1],P[0]),cross(sub(P[2],P[0]),sub(P[3],P[0]))) == -44
actual = set()
for I in combinations(range(6),3):
    p,q,r = [P[i] for i in I]
    n = cross(sub(q,p),sub(r,p))
    if n == (0,0,0):
        continue
    values = [dot(n,sub(x,p)) for x in P]
    if min(values)>=0 or max(values)<=0:
        face = tuple(i for i,x in enumerate(values) if x==0)
        actual.add(face)
assert actual == set(facets)
Z = []
for i,(a,b) in enumerate(pairs):
    values = [dot(U[i],p) for p in P]
    assert [k for k,v in enumerate(values) if v==max(values)] == [i]
    assert [k for k,v in enumerate(values) if v==min(values)] == [a,b]
    Z.append(tuple(2*x-y-z for x,y,z in zip(P[i],P[a],P[b])))
ratios = []
for n,I in zip(N,facets):
    values=[dot(n,p) for p in P]
    assert tuple(i for i,x in enumerate(values) if x==max(values))==I
    W = max(values)-min(values)
    assert W>0
    ratios.extend(Fraction(abs(dot(n,z)),2*W) for z in Z)
assert max(ratios) == Fraction(21,22)
assert all(Fraction(22,21)*r<=1 for r in ratios)
print("PASS: six exposed vertices, eight facets, 48 exact slab inequalities, maximum ratio 21/22.")
