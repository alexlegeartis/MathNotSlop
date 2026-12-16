#!/usr/bin/env python3
"""Rational comparisons in the signed cutoff and archimedean bounds.

Run with python3 (standard library only, without -O). The source input
f_D is an upper bound proved in OpenAI's spectral theorem, not by this file.
"""
from fractions import Fraction as Q
def lb(a):
    if a<1:
        raise Exception(a)
    r=0
    while a>2:
        r+=1
        a/=2
    z=(a-1)/(a+1)
    s=2*sum(z**(2*j+1)/(2*j+1) for j in range(20))
    if r: s+=r*lb(Q(2))
    return s
def ub(a):
    if a<1:
        raise Exception(a)
    r=0
    while a>2:
        r+=1
        a/=2
    z=(a-1)/(a+1)
    s=2*sum(z**(2*j+1)/(2*j+1) for j in range(20))
    s+=2*z**41/(41*(1-z*z))
    if r: s+=r*ub(Q(2))
    return s
for c,e in [(Q(7),Q('0.031')),(Q(5),Q('0.045')),(Q(11,2),Q('0.043')),(Q(4),Q('0.058'))]:
    assert (1-c*ub(c/(c-1)))/Q('2.6')>-e
for rp, n, eta, ep, save, rhs, low in [
    ('0.04202',15,'0.031','0.235','0.2314','0.19','0.60'),
    ('0.05112',11,'0.043','0.244','0.23','0.20','0.51')]:
    const=Q('0.232')+Q('0.0001')-Q('0.256040')+(Q(1,4)+Q(7,78))*ub(Q(3))-Q(save)*lb(Q(2))
    co=(Q('0.146745')+Q(rp)-Q(1,6))*n-Q(eta)-Q(ep)
    assert const<Q(rhs)
    assert co*lb(Q(10000))-Q(ep)/10000>Q(low)
    print(f'PASS spectral upper < {rhs}, lower > {low}')

for G,eta,rho,s2 in [(Q('.04202'),Q('.031'),Q('.235'),Q('.2314')),
                     (Q('.05112'),Q('.043'),Q('.244'),Q('.23'))]:
    assert Q('.48796')-Q('.58698')+Q('.3065')+eta>s2
    assert all(G*m+Q(5,13)*(1-Q(m,2))<rho for m in (1,2))
    assert G+Q(11,39)<Q(7,78)+rho and 2*G+Q(7,78)<Q(7,78)+rho
    assert G-Q(1,26)<rho-s2 and 2*G-Q(5,26)<rho-s2
assert 3*(Q('.05112')-Q('.04202')) < Q('.244')
assert Q('1.589')**3>4+3*Q('.0025')*Q('1.589')
assert ub(Q('1.589'))/2<Q('.232')
u=10**4
assert Q('.146745')*Q(1,u**11)<Q('.0001')
assert Q(1,u-1)+Q(31,2*u-3)<Q('.004')
for p,d,q in [(5,2,3),(7,3,5)]:
    assert 2**d*u**d*(Q(2,q*u)*Q(p,2)**(d-1))**q<1
assert Q(u)**2/32/12**3*Q(17,20)**12>1
assert Q(2**11,11*u)*Q(2,3)**6*Q(7,4)**9<1
assert Q(2,u)<Q(1,243)
for p in (5,7):
    U=p*p
    # An exact integer form of 4U/[p(U-1)^(2-2/p)] < 1.
    assert (4*U)**p < p**p*(U-1)**(2*p-2)
print('PASS remaining rational and archimedean comparisons')
