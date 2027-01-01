"""Directed rational width enclosure for the classical Adhikari–Pitman calliper.
Not part of the checked counterexample; used only to compare original printed
height with the exact breadth alluded to in Wichiramala's source.
"""
from fractions import Fraction as Q
from math import isqrt

def sqrt_bounds(v,D=10**14):
    z=isqrt(v.numerator*D**2//v.denominator)
    assert Q(z,D)**2<=v<Q(z+1,D)**2
    return Q(z,D),Q(z+1,D)

def atan_bounds(x,n=24):
    assert 0<=x<1 and n%2==0
    lo=sum((-1)**k*x**(2*k+1)/Q(2*k+1) for k in range(n))
    return lo,lo+x**(2*n+1)/Q(2*n+1)

def f(d):
    return 3*d**6+36*d**4+16*d**2-64

# Unique positive root by monotonicity of f, and exact one-ulp isolation.
dl=Q(104359010959498,10**14)
du=dl+Q(1,10**14)
assert f(dl)<0<f(du)
sl=sqrt_bounds(dl**2-1)[0]
su=sqrt_bounds(du**2-1)[1]
p5,p239=atan_bounds(Q(1,5)),atan_bounds(Q(1,239))
pi_lo=16*p5[0]-4*p239[1]
pi_hi=16*p5[1]-4*p239[0]
Llo=2*sl+dl+pi_lo-2*atan_bounds(su)[1]-4*atan_bounds(du/2)[1]
Lhi=2*su+du+pi_hi-2*atan_bounds(sl)[0]-4*atan_bounds(dl/2)[0]
assert 0<Llo<Lhi
blo,bhi=1/Lhi,1/Llo
a=Q(438925,10**6)
assert a<blo<bhi<a+Q(1,10000)
assert Q(4389253692594,10**13)<blo and bhi<Q(4389253692596,10**13)
print("PASS: 0.4389253692594 < b0 < 0.4389253692596.")
