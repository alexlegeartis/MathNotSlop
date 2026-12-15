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

# Return (A_d,B_d). One admissible w suffices.
def cost(d,p):
    w=min((4*d+5)//10,p-d-1)
    assert 1<=w and d+w<p and 2*(w+1)<=d
    return (max(F(3*d,d-w)-2,F(2*d,w)-2),
            max(F(d,d-w),F(d,w)))

# The two tests in Proposition 2, with j called u here.
def good(h,L,p):
    a,b=cost(h,p); c,d=cost(L,p)
    B=max(a,d)+max(b,c)
    if (L>h+2 or p-L>=6) and (p-L)*(2*h-p)>2*p+5 and p<2*h-7:
        if B+max(3,F(2*p+2,2*h-p-7))+(6 if L<=h+2 else 0)<h-2:return True
    u=min(((p-1)*h)//(2*L),h-2,p-h-2)
    assert 0<=u<=h-2 and h+u+1<p
    k=max(1+F(u+1,h)+F(1,L),1-F(u,h)+F(p,L))
    gap=2-F(6,h)-k
    if gap>0 and B+max(3,2*k/gap)<h-2:return True
    return False

# Searching close to the target z first is only an optimization.
def ok(h,L):
    z=(14*h if 6*h>=5*L else 13*L)//10
    ps=(p for p in range(L+2,2*L) if s[p])
    return any(good(h,L,p) for p in sorted(ps,key=lambda v:abs(v-z)))

bad=[(h,L) for h in range(35,600) for L in range(h,600) if not ok(h,L)]
print("failed:",bad)
assert not bad
