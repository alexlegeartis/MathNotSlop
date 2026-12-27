from fractions import Fraction as Q
from itertools import combinations
P=[(1,2,0),(-2,1,0),(1,-1,-2),(0,-1,2),(-2,-1,-1),(-2,1,-1),(-1,-2,-1)]
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def det(a,b,c): return dot(a,cross(b,c))
E=[(0,1,0),(-2,0,1),(0,0,-1),(0,0,1),(-2,-1,0),(-1,1,-1),(0,-1,0)]
assert all(dot(E[i],sub(P[i],P[j]))>0 for i in range(7) for j in range(7) if i!=j)
assert min(abs(det(sub(P[b],P[a]),sub(P[c],P[a]),sub(P[d],P[a]))) for a,b,c,d in combinations(range(7),4))==2
for a,b,c in combinations(range(7),3):
    others=[l for l in range(7) if l not in (a,b,c)]
    U,V,W=[sub(P[l],P[a]) for l in (b,c,others[0])]
    D=det(U,V,W)
    B=[]
    for l in others:
        X=sub(P[l],P[a])
        u=Q(det(X,V,W),D); v=Q(det(U,X,W),D); h=Q(det(U,V,X),D)
        B.append(((1-u-v-h,u,v),h))
    lo=[max(-z[j]/h for z,h in B if h>0) for j in range(3)]
    hi=[min(-z[j]/h for z,h in B if h<0) if any(h<0 for z,h in B) else None for j in range(3)]
    assert any(U is not None and L>U for L,U in zip(lo,hi)) or sum(lo)>1 or (hi[0] is not None and sum(hi)<1)
def hull(vals):
    def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def chain(A):
        H=[]
        for x in A:
            while len(H)>=2 and orient(H[-2],H[-1],x)<=0: H.pop()
            H.append(x)
        return H
    A=sorted(vals)
    return chain(A)[:-1]+chain(A[::-1])[:-1]
exception=[]
for i,j in combinations(range(7),2):
    v=sub(P[j],P[i]); a=cross(v,(1,0,0))
    if a==(0,0,0): a=cross(v,(0,1,0))
    b=cross(v,a)
    vals=[(dot(a,P[k]),dot(b,P[k]),k) for k in range(7) if k!=j]
    assert len({x[:2] for x in vals})==6
    E=[x[2] for x in hull(vals)]
    K=[k for k in E if k!=i]
    if i in E and len(K)==3:
        a,b,c=K; u=sub(P[b],P[a]); w=sub(P[c],P[a])
        h1=det(u,w,sub(P[i],P[a]));h2=det(u,w,sub(P[j],P[a]))
        assert h1*h2>0
        exception.append((i+1,j+1,h1,h2))
    else:
        assert len(K)>=4
assert exception==[(1,3,14,22),(5,7,-33,-19)]
print("PASS: seven exposed vertices, 35 triple-plane cases, 21 pair directions")
