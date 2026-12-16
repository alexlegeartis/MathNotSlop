#!/usr/bin/env python3
"""Exact finite verification for the distinct-exponent branch.

Run with python3 (standard library only, without -O). There is no
floating-point calculation, external input, or unbounded search in u.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import isqrt, prod

def prime(n):
    return n >= 2 and all(n%d for d in range(2,1+isqrt(n)))

def around_atan(d):
    x=Q(1,d)
    lo=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(72))
    return lo, lo+x**145/145
a,b=around_atan(5);c,d=around_atan(239)
pi0,pi1=16*a-4*d,16*b-4*c
W=10**74
def fld(f):
    return f.numerator//f.denominator
def rad(i,q):
    t0,t1=i*pi0/q,i*pi1/q
    def sinpart(t,low):
        s=Q(0); v=t
        for k in range(44 if low else 45):
            s+=(-1)**k*v
            v*=t*t/((2*k+2)*(2*k+3))
        return s
    assert 0<t0<=t1<pi0/2
    l=fld(2*W*sinpart(t0,True))
    h=fld(2*W*sinpart(t1,False))+1
    assert 0<l<h and h-l<4
    return l,h

def root(n,a):
    if n==0: return 0
    l=0;h=1<<((n.bit_length()+a-1)//a)
    while h-l>1:
        m=(l+h)//2
        if m**a<=n: l=m
        else: h=m
    return l
def test(u,p,q,wheel):
    v=(u**p+1)//(u+1)
    if any(pow(v%s,(s-1)//q,s) not in [0,1] for s in wheel):
        return False
    return root(v,q)**q==v

print('p q candidates largest_interval_endpoint enclosure_width hits')
for p in [5,7]:
    d=(p-1)//2
    for q in range(3,(p-1)**2,2):
        if not prime(q) or q==p or q<=d: continue
        qr=[rad(i,q) for i in range(1,1+(q-1)//2)]
        guard=3*(q+1)
        X=set(range(2,10000))
        maxedge=0
        span=0
        for v in combinations_with_replacement(qr,d):
            L=prod(y for x,y in v)
            H=prod(x for x,y in v)
            A=(p**q)*(W**(2*q*d))
            l0=root(A//(L**(2*q)),2*d)
            h0=root(A//(H**(2*q)),2*d)+1
            assert l0<=h0 and h0-l0<=2
            span=max(span,h0-l0)
            maxedge=max(maxedge,h0+guard)
            X.update(range(max(10000,l0-guard),h0+guard+1))
        wheel=[]
        j=1
        while len(wheel)<2:
            if prime(j*q+1): wheel.append(j*q+1)
            j+=1
        hits=[u for u in sorted(X) if test(u,p,q,wheel)]
        print(p,q,len(X),maxedge,span,hits)
        assert not hits
