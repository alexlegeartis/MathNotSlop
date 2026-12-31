import numpy as np
from math import frexp, ldexp
from fractions import Fraction
for X in (1010, 10**10):
    N, M = 1000, 4096
    Y = np.concatenate([2.0**k*(1+np.arange(M,dtype=np.float64)/M)
                        for k in range(34)])
    A, E, K = 1.0, 0, 0
    for n in range(1,N+1):
        y = np.append(Y[Y<X-n+1], X-n+1.)
        g = y+n-1
        K = max(K,len(y))
        if n==1:
            f=g
        else:
            p = np.minimum(np.searchsorted(pg,g,side='right')-1,len(pg)-2)
            lo,hi = pg[p],pg[p+1]
            f = last[p]*((hi-g)/(hi-lo)) + last[p+1]*((g-lo)/(hi-lo))
        r=1/f
        H=np.append(0.,np.cumsum(np.diff(g)*(r[:-1]+r[1:])/2))
        fac=H[-1]
        A,e=frexp(fac/A)
        E=e-E
        last=H/fac
        pg=g
    value=ldexp(A,E)
    bound=Fraction(N,M*M)+Fraction(4*N*(K+20),2**53)
    v=Fraction(value)
    L,U=v*(1-bound),v/(1-bound)
    print(value,K,float(bound),L,U)
    if X == 1010:
        assert Fraction(53143,10000) < L < U < Fraction(53150,10000)
    else:
        assert 185302 < L < U < 185325
