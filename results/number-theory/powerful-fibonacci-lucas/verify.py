#!/usr/bin/env python3
"""Exact arithmetic replay for the powerful Fibonacci and Lucas classification."""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt
import json
import sys

def logbounds(x):
    x=Q(x); scale=0
    assert x>=1
    while x>=2:
        x/=2
        scale+=1
    def core(y):
        z=(y-1)/(y+1)
        s=2*sum(z**(2*j+1)/Q(2*j+1) for j in range(22))
        return s, s+2*z**45/(45*(1-z*z))
    a,b=core(x)
    lo2,hi2=core(Q(2))
    return a+scale*lo2, b+scale*hi2

def constants():
    assert Q(559,250)**2<5<Q(9,4)**2
    assert logbounds(Q(809,500))[0]>Q(12,25)
    assert logbounds(Q(13,8))[1]<Q(1,2)
    assert Q(79,100)**2 < Q(5,8) < Q(949,1200)**2
    assert Q(791,1000)**2>Q(5,8)
    assert Q(79,100)**2 < Q(5,8) < Q(4,5)**2
    assert 4<8*Q(179,100)/3-1/Q(179,100)
    assert 8*Q(9,5)/3-1/Q(9,5)<5
    assert logbounds(Q(8,3)*Q(1791,1000)**2)[1]<Q(215,100)
    assert logbounds(12)[1]<Q(249,100)
    assert logbounds(6)[1]<Q(18,10)
    assert logbounds(5)[1]/2<Q(805,1000)
    assert logbounds(54)[1]<4
    assert logbounds(400)[1]<6
    assert logbounds(6)[0]>1
    assert Q(17,400)*Q(12,25)*400>6+Q(21,100)*(6+4)
    assert (Q(17,400)*Q(12,25)-Q(21,40000))*11>Q(21,100)
    assert 2*Q(249,100)+Q(215,100)+Q(18,10)+Q(805,1000)+Q(1,1000)-4*Q(9752,10000)<6
    assert Q(193,2**32)<1 and Q(1,2**64)<Q(1,1000)
    arctan=lambda u,n: sum((-1)**j*u**(2*j+1)/Q(2*j+1) for j in range(n))
    pi0=Q(314159,100000)
    assert 16*arctan(Q(1,5),10)-4*arctan(Q(1,239),9)>pi0
    gamma0=Q(57720,100000)
    assert sum(Q(1,i) for i in range(1,101))-logbounds(100)[1]-Q(1,200)>gamma0
    x=Q(854970354,100000000)
    assert (Q(790569415,1000000000))**2<Q(5,8)
    assert Q(8,3)*(1+Q(790569415,1000000000))**2>x
    psi_up=(x*(1-gamma0+logbounds(x/(x-1))[1])+logbounds(x-1)[1])/(2*(x-1))
    assert psi_up-(1+logbounds(2*pi0)[0])/2 < -Q(9752,10000)

def verify(d):
    assert (d['limit'],d['sieve_limit'],d['trial_limit'])==(399,2000000,1000000)
    W={k:int(v) for k,v in d['large_witnesses'].items()}
    C={int(k):rows for k,rows in d['certificates'].items()}
    assert len(W)==57
    @lru_cache(maxsize=None)
    def prime(p):
        if p<d['trial_limit']:
            assert p>=2 and (p==2 or p%2 and all(p%q for q in range(3,isqrt(p)+1,2)))
            return
        rows=C[p]
        D=1
        seen=set()
        for q,e,a in rows:
            q=int(q)
            assert 2<=q<p and type(e)==int and e>0 and 2<=a<p and q not in seen
            prime(q)
            seen.add(q)
            D*=q**e
            assert pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
        assert (p-1)%D==0 and D*D>p
    B=d['sieve_limit']
    sieve=bytearray(b'\x01')*(B+1)
    sieve[0]=sieve[1]=0
    for p in range(2,isqrt(B)+1):
        if sieve[p]:
            sieve[p*p::p]=b'\x00'*((B-p*p)//p+1)
    primes=[p for p in range(2,B+1) if sieve[p]]
    F,F1,L,L1=0,1,2,1
    count=[0,0]; used=set(); exc={}
    E={'F1':1,'F2':1,'F6':8,'F12':144,'L1':1,'L3':4}
    assert L==2
    for n in range(1,400):
        F,F1,L,L1=F1,F+F1,L1,L+L1
        for type_,m in (('F',F),('L',L)):
            k=type_+str(n)
            if k in E:
                assert E[k]==m
                exc[k]=m
                continue
            p=W.get(k)
            if p is not None:
                assert p>B
                prime(p)
                used.add(k)
                count[1]+=1
            else:
                p=next((q for q in primes if m%q==0 and m%(q*q)!=0),None)
                assert p is not None, (k,m)
                count[0]+=1
            assert m%p==0 and m%(p*p)!=0, (k,m,p)
    assert used==set(W) and count==[735,57] and E==exc
    print('PASS: 399 Fibonacci + 399 Lucas terms, 735 sieve + 57 certified prime witnesses, six exceptions.')
    print('Verified Pocklington certificates:',sum(p>=d['trial_limit'] for p in C),'available records.')
    print('Powerful indices: F = 1,2,6,12; L = 1,3.')

if __name__=='__main__':
    constants()
    verify(json.load(open(sys.argv[1],encoding='utf-8')))
