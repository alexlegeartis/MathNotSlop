#!/usr/bin/env python3
"""Rational replay of the regular-polygon cap-variance volume bound."""
from fractions import Fraction as F
from math import isqrt

Q = 10**15

def sqrt_bounds(x):
    assert x >= 0
    a = isqrt((x.numerator * Q**2) // x.denominator)
    return F(a,Q), F(a+1,Q)

assert F(327,320)**6 * F(4,243) < F(7,50)**2

def upper(n):
    # 333/106 < pi < 355/113. The pointwise integrand is increasing in m
    # for each parity. Refine the radial integration only after bounding m.
    p, m = F(333,106), F(355,113*n)
    assert m <= F(1,4)
    E2 = m**4*(F(1,4)+F(49,625)*m*m)
    C = 1 + F(28,75)*m + F(25,12)*m*m + 4*E2/(m*m)
    B = 1 + m*m/2 + m**4/8 if n%2 else F(1)
    mean = F(2,3)*(C*sqrt_bounds(C)[1]-(C-1)*sqrt_bounds(C-1)[0])
    if not n%2:
        L = 2*m*m + 3*E2/(m*m)
        mean -= L/(6*sqrt_bounds(C)[1])
    den = 2*sqrt_bounds(p*(1-F(2,3)*m*m)**3)[0]
    return B*m*mean/den

p, q = upper(14), upper(15)
assert p < F(5472,100000) and q < F(5215,100000)
assert max(p,q) < F(5472,100000) < F(5584,100000)
print("n >= 14: even/odd rigorous upper bounds", float(p), float(q), "< 0.05472 < square benchmark 0.05584")

def odd13_mesh(N):
    # Both exact meshes use upper endpoints for each monotone positive term.
    p, pup = F(333,106), F(355,113)
    m = pup/13
    B = 1 + m*m/2 + m**4/8
    R = 1+m*m/2
    L = sqrt_bounds(R*R+m+m*m/2)[1]
    E = m*m*sqrt_bounds(F(1,4)+F(49,625)*m*m)[1]
    E0 = F(7,25)*m**3
    assert E >= E0
    angles = []
    for j in range(1,N+1):
        s = pup*j/(2*N)
        # sin is increasing on [0,pi/2], and its degree-five upper Taylor
        # polynomial increases on [0,pup/2], since p'(s)=1-s²/2+s⁴/24.
        assert 1-s*s/2+s**4/24 > 0
        angles.append(s-s**3/6+s**5/120)
    total = F(0)
    for i in range(N):
        a,b = F(i,N),F(i+1,N)
        rad = 1-a*a+F(28,75)*m+(2*b+F(1,12))*m*m+(((1+b)*E+(1-b)*E0)/m)**2
        v = min(m*sqrt_bounds(rad)[1], 2*R*(1-a))
        total += (b*b-a*a)*sum(min(v,2*L*b*s) for s in angles)/N
    return B*total/(2*sqrt_bounds(p*(1-F(2,3)*m*m)**3)[0])

v13 = odd13_mesh(200)
assert v13 < F(5554,100000) < F(5584,100000)
print("n=13 odd mesh upper bound",float(v13),"< 0.05554 < 0.05584")

def even12_mesh(N):
    assert N%3==0
    p, pup = F(333,106), F(355,113)
    ml, m = p/12,pup/12
    assert m <= F(2,7)
    assert F(36,35)**6*F(4,243)<F(7,50)**2
    a0 = 1-m*m/2
    a1 = 1-ml*ml/2+m**4/24
    b1 = 1-ml*ml/6+m**4/120
    L = sqrt_bounds(1+m)[1]
    E = m*m*sqrt_bounds(F(1,4)+F(49,625)*m*m)[1]
    e = F(7,25)*m**3
    angles = []
    for j in range(1,N+1):
        z = pup*j/(2*N)
        S = z-z**3/6+z**5/120
        angles.append((2*L*S, 2*sqrt_bounds((S+e)**2+(E+e)**2/4)[1]))
    ends = [N//3-1,2*N//3-1,N-1]
    Cscale=10**11 # bound mesh summands above by this fixed rational grid
    def up(x):
        return -((-x.numerator*Cscale)//x.denominator)
    coarse_acc=fine_acc=F(0)
    for i in range(N):
        r0,r1=F(i,N),F(i+1,N)
        radicand = 1-r0*r0+F(28,75)*m+(r1+r1*r1+F(1,12))*m*m+((1+r1)*E/m)**2
        v=min(m*sqrt_bounds(radicand)[1],2*(1-r0))
        SH=[min(a,b) if r1<=a0 else a for a,b in angles]
        WW=[up(min(v,r1*a))for a in SH]
        w=(r1*r1-r0*r0)/Cscale
        fine_acc += w*sum(WW)/N
        coarse_acc += w*sum(WW[j]for j in ends)/3
    return (b1*a1*fine_acc+b1**3*m*m/(8*a0)*coarse_acc)/(2*sqrt_bounds(p*(1-F(2,3)*m*m)**3)[0])

v12 = even12_mesh(900)
assert v12 < F(5573,100000) < F(5584,100000)
print("n=12 even phase mesh upper bound",float(v12),"< 0.05573 < 0.05584")
