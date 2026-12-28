#!/usr/bin/env python3
"""Exact finite integer bounds on the Sullivan–Watling mean constant."""
Q = 10**15
D, T = 1000, 2000

def ceil(a,b):
    return (a+b-1)//b

lo,hi = {},{}
for j in range(1,26):
    s = sum(Q//t**(j+1) for t in range(1,T+1))
    lo[j] = s + Q//(j*(T+1)**j)
    hi[j] = s + T + ceil(Q,j*T**j)

phi = list(range(D+1))
for p in range(2,D+1):
    if phi[p] == p:
        for d in range(p,D+1,p):
            phi[d] -= phi[d]//p

L,U = 0,Q//D**2
for d in range(2,D+1):
    for j in range(1,26):
        den=d**(j+3)
        a=lo[j]*phi[d]//den
        b=ceil(hi[j]*phi[d],den)
        if j%2:
            U+=b
            if j<=24:
                L+=a
        else:
            U-=a
            L-=b

assert (L,U)==(143863124520109,143864155919033)
assert U*100000 < 14387*Q
print(L,U,Q)

