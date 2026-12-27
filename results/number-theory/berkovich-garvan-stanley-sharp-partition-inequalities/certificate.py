import math
from fractions import Fraction

N=7000
Q=10**50
# All enclosures are scaled by Q. Fractions and integers only.
mulL=lambda a,b:a*b//Q
mulU=lambda a,b:(a*b+Q-1)//Q
sqrtL=lambda a:math.isqrt(a*Q)
sqrtU=lambda a:math.isqrt(a*Q)+1

def arctan_bounds(k,M):
    s=sum((Fraction((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(M)),Fraction(0))
    t=s+Fraction((-1)**M,(2*M+1)*k**(2*M+1))
    return min(s,t),max(s,t)

a,b=arctan_bounds(5,42);c,d=arctan_bounds(239,16)
pl=(16*a-4*d)*Q;pu=(16*b-4*c)*Q
PL=pl.numerator//pl.denominator;PU=-(-pu.numerator//pu.denominator)
assert PL<PU
s2l=sqrtL(2*Q);s2u=sqrtU(2*Q)
ss=[(sqrtL(2*Q-s2u)//2,(sqrtU(2*Q-s2l)+1)//2),
    (sqrtL(2*Q+s2l)//2,(sqrtU(2*Q+s2u)+1)//2)]
zL=sqrtL(13*Q//6);zU=sqrtU(-(-13*Q//6))

def expb(xL,xU):
    l=xL//512;u=(xU+511)//512
    assert u<Q
    sl=su=tl=tu=Q
    for j in range(1,51):
        tl=tl*l//(Q*j);tu=-(-tu*u//(Q*j));sl+=tl;su+=tu
    # tail < 3/51! < 1/Q
    su+=1
    for _ in range(9): sl=mulL(sl,sl);su=mulU(su,su)
    return sl,su

for i,r in enumerate([1,3]):
    f=[1]+[0]*N
    for j in range(1,N+1):
        e=1+int(j%8 in [r,2,4,6,8-r])
        for _ in range(e):
            for k in range(j,N+1):f[k]+=f[k-j]
    cL=zL*Q//(32*ss[i][1]);cU=-(-zU*Q//(32*ss[i][0]))
    fails=[];min_margin=1.
    for n in range(1+i,N+1):
        xL=mulL(PL,sqrtL(13*n*Q//3))//2
        xU=(mulU(PU,sqrtU(-(-13*n*Q//3)))+1)//2
        EL,EU=expb(xL,xU)
        lo=mulL(cL,EL);hi=mulU(cU,EU)
        target=n*f[n]*Q
        ok=(target<lo if i==0 else target>hi)
        if not ok:fails.append(n)
        margin=float((lo-target)/lo if i==0 else (target-hi)/hi)
        min_margin=min(min_margin,margin)
    assert not fails
    print(i,'failed',len(fails),fails[:10], 'min certified relative margin',min_margin, 'last digit count',len(str(f[-1])),flush=True)
