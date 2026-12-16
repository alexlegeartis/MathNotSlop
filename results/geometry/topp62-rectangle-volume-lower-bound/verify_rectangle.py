"""Exact rational certificate for the h=4/5 perimeter-halving rectangle."""
from fractions import Fraction as F
from math import isqrt
def C(x): return x if isinstance(x,I) else I(x,x)
class I:
    def __init__(self,l,h): self.l,self.h=F(l),F(h); assert self.l <=self.h
    def __add__(a,b): b=C(b); return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a):return I(-a.h,-a.l)
    def __sub__(a,b):return a+-C(b)
    def __rsub__(a,b):return C(b)+-a
    def __mul__(a,b):
        b=C(b); t=[x*y for x in (a.l,a.h) for y in (b.l,b.h)];return I(min(t),max(t))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=C(b);assert b.l*b.h>0;return a*I(1/b.h,1/b.l)
    def __rtruediv__(a,b):return C(b)/a
    def rt(a):
        assert a.l>0
        N=10**36
        L=isqrt(a.l.numerator*N*N//a.l.denominator)
        H=isqrt(a.h.numerator*N*N//a.h.denominator)+1
        return I(F(L,N),F(H,N))
    def __repr__(a): return str((float(a.l),float(a.h)))
h=F(5,12);t=F(5,14);z0=1-2*t;z1=h-1+2*t
a0=z0*z0;a1=a0+z1*z1;b0=t*t;b1=h*h+(1-3*t)**2
ea=z1*z1;eb=h*h+z0*z0;ell=b0+a0

# Boundary positions in arclength units from the lower-left corner and
# labels of the ten net vertices (paired by s -> 2t-s modulo 2(1+h)).
perimeter=2*(1+h)
positions=[0,t,2*t,1,1+z1,1+h,1+h+t,1+h+2*t,2+h,perimeter-z0]
net=[(F(0),F(0)),(t,0),(2*t,0),(1,0),(1,z1),(1,h),
     (1-t,h),(1-2*t,h),(0,h),(0,z0)]
labels=[0,4,0,2,3,1,5,1,3,2]  # A,X,A,B,D,C,Y,C,D,B
assert all(a<b for a,b in zip(positions,positions[1:]))
for i,s in enumerate(positions):
    j=positions.index((2*t-s)%perimeter)
    assert labels[i]==labels[j]
tris=[(0,1,9),(1,2,6),(2,3,4),(2,4,6),(4,5,6),(1,6,7),(1,7,9),(7,8,9)]
raw={}
folded={}
def norm2(a,b):return sum((x-y)**2 for x,y in zip(a,b))
def cross2(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
for tri in tris:
    assert cross2(*(net[i] for i in tri))>0
    for i,j in zip(tri,tri[1:]+tri[:1]):
        edge=tuple(sorted((i,j))); raw[edge]=raw.get(edge,0)+1
        edge2=tuple(sorted((labels[i],labels[j])))
        assert edge2[0]!=edge2[1]
        dist=norm2(net[i],net[j])
        assert folded.setdefault(edge2,dist)==dist
B={tuple(sorted((i,(i+1)%10))) for i in range(10)}
assert len(raw)==17 and all(k== (1 if e in B else 2) for e,k in raw.items()) and B<=set(raw)
def alternating(e,f):
    a,b=e;c,d=f
    return len(set(e+f))==4 and (a<c<b)!=(a<d<b)
assert not any(alternating(e,f) for e in raw for f in raw)
lens={(0,2):a0,(1,3):a0,(0,3):a1,(1,2):a1,
      (0,4):b0,(1,5):b0,(0,5):b1,(1,4):b1,
      (2,3):ea,(4,5):eb,(2,4):ell,(3,5):ell}
assert folded==lens
r1=ea/4;r2=eb/4;u=(a1-a0)/4;v=(b1-b0)/4;w=(a0+a1)/2-r1;z=(b0+b1)/2-r2
def metric(x):
    x=C(x)
    ay=r1-u*u/x;by=r2-v*v/x;cz=w-x;dz=z-x
    a,b,c,d=(p.rt() for p in (ay,by,cz,dz))
    q=(r1+r2+w+z-2*x-ell)/2-u*v/x
    return a*b-c*d-q, (x.rt(),u/x.rt(),v/x.rt(),a,b,c,d)
lo=F(44084910,10**9);hi=F(44084913,10**9)
f0=metric(lo)[0];f1=metric(hi)[0]
assert f0.h<0<f1.l or f1.h<0<f0.l
_,(s,ux,vx,a,b,c,d)=metric(I(lo,hi))
P=[(s,C(0),C(0)),(-s,C(0),C(0)),(ux,a,c),(-ux,-a,c),(vx,b,-d),(-vx,-b,-d)]
side=[2,3,5,4]
faces=[[i,side[j],side[(j+1)%4]] for i in [0,1] for j in range(4)]
assert {frozenset(i) for i in faces}=={frozenset(labels[j] for j in tri) for tri in tris}
def sub(a,b):return [x-y for x,y in zip(a,b)]
def det(a,b,c):
  return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
V=C(0); margin=None
for i,j,k in faces:
    ss=[det(sub(P[j],P[i]),sub(P[k],P[i]),sub(P[m],P[i])) for m in range(6) if m not in (i,j,k)]
    assert all(x.l>0 for x in ss) or all(x.h<0 for x in ss)
    if ss[0].l>0:
        j,k=k,j
        ss=[-x for x in ss]
    current=min(-x.h for x in ss)
    margin=current if margin is None else min(margin,current)
    V+=det(P[i],P[j],P[k])/6
W=V/(h*C(h).rt())
assert V.l>0 and W.l>F(6674101,100000000) and W.h<F(6674102,100000000)
print("opposite endpoint signs:",f0,f1)
print("minimum outward support gap:",float(margin))
print("certified unit-area volume interval:",W)
