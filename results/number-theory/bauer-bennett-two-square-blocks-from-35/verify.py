#!/usr/bin/env python3
"""Run with Python 3.8+ without -O."""
if not __debug__:
    raise RuntimeError("The certificate relies on assertions: do not use -O.")
from fractions import Fraction as F
from math import isqrt

# Check all integer floors of x from 735 through 4,000,000.
N=4_005_000
s=bytearray(b"\1")*(N+1)
s[:2]=b"\0\0"
for i in range(2,isqrt(N)+1):
    if s[i]:s[i*i::i]=bytes((N-i*i)//i+1)
p=0
for x in range(N,734,-1):
    if x<=4_000_000:assert p and 245*p<=253*x,x
    if s[x]:p=x

primes=[n for n in range(2,1200) if s[n]]

def cost(d,p):
    w=min((4*d+5)//10,p-d)
    assert 1<=w and d+w<=p and 2*w+2<=d
    return (max(F(3*d,d-w)-2,F(2*d,w)-2),
            max(F(d,d-w),F(d,w)))

def test(h,L,p,opt=0):
    a,b=cost(h,p)
    c,d=cost(L,p)
    if opt&1:a=b=max(F(2*h,h-3),F(h,p-h))
    if opt&2:c=d=max(F(2*L,L-3),F(L,p-L))
    if h%2==0:a=b=F(0)
    if L%2==0:c=d=F(0)
    S,T=max(a,d),max(b,c)
    P,Q=p-h,p-L
    r=F(h-2,L-2)
    budget=h-2-S-r*T
    if budget<=2: return False
    J=2
    def base(R):
        return max((r+2*R)/(1-R)+max(0,1/(1-R)-S),
                   (1+max(2*R-1,2*R*r))/(1-R)+r*max(0,1/(1-R)-T),
                   ((1+r)/2+2*R)/(1-R))
    if (p<2*h-4 and (L>h+2 or Q>=(6 if L==h else 3 if L==h+1 else 4))
        and p*(Q+F((L-h)*(L-2),L+h-2))>p+2*P*Q):
        A0=2 if L==h else 4 if L==h+1 else 0
        R=F(P,h)
        lam=(p-1)*(1+r)*h/(2*p*(2*h-4-p))
        if max(J,(1-F(A0,h))*max(base(R),lam))+A0<budget: return True
    j=min((h*p-L)//(2*L),p-h-1,h-2)
    assert 0<=j<=h-2 and h+j+1<=p
    t=F(Q,L)
    R=max(F(j+1,h),1-F(j+1,h)+t)
    k=max(1+F(j+1,h)+F(1,L),1-F(j,h)+F(p,L))
    if R>=1 or k>=2-F(3,h): return False
    lam=(F(1,2)+t)*(1+r)/(1-R)+max(0,2*R/(1-R)-S)
    return max(J,base(R),lam)<budget
def ok(h,L):
    target=14*h if 6*h>=5*L else 13*L
    ps=sorted((p for p in primes if L+1<p<2*L),key=lambda p:abs(10*p-target))
    return any(test(h,L,p,o) for p in ps for o in range(4))
for lo,hi,count in ((15,34,11510),(35,599,159895)):
    pairs=[(h,L) for h in range(lo,hi+1) for L in range(h,600)]
    assert len(pairs)==count
    bad=[(h,L) for h,L in pairs if not ok(h,L)]
    print('checked:',len(pairs),'failed:',bad)
    assert not bad
