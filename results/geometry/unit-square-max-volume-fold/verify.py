#!/usr/bin/env python3
"""Exact verification of the unique optimal perimeter-halving fold of a unit square.

The proof, finite crease nets and algebraic coordinates are in solution.md.
SymPy supplies exact resultants, factorization and rational root isolation.
Fraction interval bounds, derivative signs, and volume comparisons are exact.
Printed decimals are for orientation only.
"""
import sympy as s
t,x=s.symbols('t x')
AX=t**2
AY=1+(1-3*t)**2
AB=(1-2*t)**2
AD=AB+4*t**2
BD=4*t**2
XY=1+AB
AC=1+(1-4*t)**2
BX=t**2+AB
DX=1-4*t+13*t**2
num=lambda z:s.Poly(s.cancel(z).as_numer_denom()[0],x,t)
def build(a0,a1,b0,b1,E_a,E_b,c):
    r1=E_a/4;r2=E_b/4
    u=(a1-a0)/4; v=(b1-b0)/4
    w=(a1+a0)/2-r1; z=(b1+b0)/2-r2
    AY=r1-u*u/x; BY=r2-v*v/x; CZ=w-x; DZ=z-x
    U=AY*BY
    V=CZ*DZ
    Q=s.factor((r1+r2+w+z-2*x-c)/2-u*v/x)
    P=num((Q*Q-U-V)**2-4*U*V).primitive()[1]
    print('P degree',P.degree(x),P.degree(t), flush=True)
    H=s.cancel((U-V-Q**2)/(2*CZ*Q))
    R=s.cancel((U-V+Q**2)/(2*AY*Q))
    D=s.cancel(v/x-R*u/x)
    V2=s.cancel(4*x*s.cancel((AY+BY+2*AY*R)*(CZ+DZ+2*CZ*H))/9)
    T={ 'left_y':AY,'right_y':BY,'left_z':CZ,'right_z':DZ,'Q':Q,
        'H':H, 'R':R,'convex1':1+H+D,'convex2':1+H-D,
        'convex3':R*(1+H)+H*D,'convex4':R*(1+H)-H*D}
    return P,T,V2

from fractions import Fraction as F
R=s.Rational

def point(z):
    f=F(int(s.numer(z)),int(s.denom(z)))
    return f,f
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):
    v=[p*q for p in a for q in b]
    return min(v),max(v)
def div(a,b):
    assert b[0]*b[1]>0,(a,b)
    return mul(a,(1/b[1],1/b[0]))
def sign(a):return 1 if a[0]>0 else -1 if a[1]<0 else 0
def eval_univ(poly,xv):
    acc=(F(0),F(0))
    for q in poly.all_coeffs():
        acc=add(mul(acc,xv),point(q))
    return acc
def evaluator(expr):
    num_,den=s.cancel(expr).as_numer_denom()
    def make(b):
        return [s.Poly(co,t) for co in s.Poly(b,x).all_coeffs()]
    return make(num_),make(den)
def eval_2d(p,xv,tv):
    acc=F(0),F(0)
    for q in p:
        acc=add(mul(acc,xv),eval_univ(q,tv))
    return acc
def eval_expr(ev,xv,tv):
    return div(eval_2d(ev[0],xv,tv),eval_2d(ev[1],xv,tv))
def at_t_and_x(P, Evs, crit_t, require_one=True):
    real = P.as_expr().subs(t,crit_t)
    polynomial = s.Poly(real,x)
    xs = polynomial.intervals(eps=R(1,10**24))
    assert len(xs) == polynomial.count_roots(-s.oo,s.oo)
    ret=[]
    for j,((a,b),_) in enumerate(xs):
        xi=(point(a)[0],point(b)[0])
        ss=[sign(eval_expr(ev,xi,point(crit_t))) for ev in Evs[:-2]]
        assert all(v in (-1,1) for v in ss),(crit_t,j,ss)
        if not all(v==1 for v in ss):continue
        ds=sign(eval_expr(Evs[-2],xi,point(crit_t)))
        ret.append((j,xi,ds))
    if require_one:
        assert len(ret)==1,(crit_t,ret)
    return ret
def cad(P,T,V2,lo,hi):
    P=s.Poly(P,x,t)
    pe=P.as_expr()
    deriv=s.cancel((P.diff(x).as_expr()*s.diff(V2,t)-P.diff(t).as_expr()*s.diff(V2,x))/P.diff(x).as_expr())
    q=T['Q']
    T={'x':x,**{k:v for k,v in T.items() if k!='Q'}}
    fac=set()
    all_polys=[s.Poly(P,x).LC(),P.diff(x).as_expr(),s.cancel(q).as_numer_denom()[0],s.cancel(q).as_numer_denom()[1]]
    for exp in [*T.values(),deriv,V2]:
        a,b=s.cancel(exp).as_numer_denom()
        all_polys.append(b)
        if exp is not V2: all_polys.append(a)
    for b in all_polys:
        res=s.resultant(pe,b,x)
        assert res != 0
        fac.update(s.Poly(f,t).monic().as_expr() for f,m in s.factor_list(res,t)[1])
    cuts=[]
    for f in fac:
        factor = s.Poly(f,t)
        roots = factor.intervals(eps=R(1,10**19),inf=lo,sup=hi)
        assert len(roots) == factor.count_roots(lo,hi)
        for (a,b),m in roots:
            assert m == 1 and factor.count_roots(a,b) == 1
            if (a,b) in ((lo,lo),(hi,hi)):continue
            assert lo<a<=b<hi
            cuts.append((a,b,s.degree(f,t),f))
    cuts.sort()
    assert all(cuts[i][1]<cuts[i+1][0] for i in range(len(cuts)-1))
    rows=[]
    Evs=[evaluator(e) for e in [*T.values(),deriv,V2]]
    work=[(lo,lo,0,None)]+cuts+[(hi,hi,0,None)]
    for (a,b,_,_), (c,d,_,_) in zip(work,work[1:]):
        tau=(b+c)/2
        j,xb,ds=at_t_and_x(P,Evs,tau)[0]
        assert ds != 0
        rows.append((tau,j,xb,ds))
    print('cuts',[(float(a),n) for a,b,n,_ in cuts],flush=True)
    print('cells',[(float(tau),j,ds)for tau,j,_,ds in rows],flush=True)
    peaks=[(k,work[k+1]) for k in range(len(rows)-1) if rows[k][3]>0>rows[k+1][3]]
    print('peaks',[(i,(float(a),float(b),deg)) for i,(a,b,deg,_) in peaks],flush=True)
    assert len(peaks)==1 and rows[0][3]==1 and rows[-1][3]==-1
    i,(a,b,n,f)=peaks[0]
    # Peak is neither root of discriminant nor of leading coefficient.
    g=s.gcd(s.Poly(f,t),s.Poly(s.resultant(pe,P.diff(x).as_expr(),x),t))
    assert g.degree()==0
    g=s.gcd(s.Poly(f,t),s.Poly(s.Poly(P,x).LC(),t))
    assert g.degree()==0
    # Prove the null of P stays in a tight rational rectangle across [a,b].
    # The sample at a is outside every cut. At a rational cut use tiny offset instead.
    assert a<b
    j,xb,inc=at_t_and_x(P,Evs,a)[0]
    xv=(xb[0]-F(1,10**15),xb[1]+F(1,10**15))
    tv=point(a)[0],point(b)[0]
    assert sign(eval_univ(s.Poly(pe.subs(x,R(xv[0].numerator,xv[0].denominator)),t),tv))
    assert sign(eval_univ(s.Poly(pe.subs(x,R(xv[1].numerator,xv[1].denominator)),t),tv))
    import math
    assert all(sign(eval_expr(ev,xv,tv))==1 for ev in Evs[:-2])
    assert sign(eval_expr(evaluator(q),xv,tv)) != 0
    vl=eval_expr(Evs[-1],xv,tv)
    print('maximum t:', a, b, 'x:',tuple(map(float,xv)),'V²:',tuple(map(float,vl)),
          'V:',tuple(math.sqrt(float(x))for x in vl),flush=True)
    print('peak polynomial:',f,flush=True)
    return vl,rows,work


def verify_nets():
    """Check the two planar triangulations, and their folded edge data."""
    from collections import Counter
    A,B,C,D=(s.S(0),s.S(0)),(1,0),(1,1),(0,1)
    X,Y=(t,0),(1-t,1)
    a,b,c,d=(2*t,0),(0,1-2*t),(1-2*t,1),(1,2*t)
    q,qp=((1+4*t)/3,0),(0,(1-2*t)/3)
    J=lambda p:(1-p[0],1-p[1])
    orient=lambda p0,p1,p2:s.factor((p1[0]-p0[0])*(p2[1]-p0[1])-
                                    (p1[1]-p0[1])*(p2[0]-p0[0]))
    sq=lambda p0,p1:s.expand(sum((u-v)**2 for u,v in zip(p0,p1)))
    L=[(0,1,9),(1,2,6),(2,3,4),(2,4,6),(4,5,6),
       (1,6,7),(1,7,9),(7,8,9)]
    S=[(0,1,13),(1,2,9),(1,9,12),(1,12,13),(2,3,5),(2,5,8),
       (2,8,9),(3,4,5),(5,6,8),(6,7,8),(9,10,12),(10,11,12)]
    for p,tris in [
        ((A,X,a,B,d,C,Y,c,D,b),L),
        ((A,X,a,q,B,d,J(qp),C,Y,c,J(q),D,b,qp),S)
    ]:
        n=len(p)
        areas=[orient(p[i],p[j],p[k]) for i,j,k in tris]
        assert s.expand(sum(areas)) == 2
        for f in areas:
            assert f.subs(t,s.Rational(1,4)) > 0
            f=s.Poly(f,t)
            # Endpoints may degenerate, and have been excluded from the nets.
            for v0 in (0,s.Rational(1,2)):
                while f.eval(v0)==0:
                    f=f.exquo(s.Poly(t-v0,t))
            assert f.count_roots(0,s.Rational(1,2)) == 0
        edges=Counter(tuple(sorted((i,j))) for tri in tris
                      for i,j in zip(tri,tri[1:]+tri[:1]))
        boundary={tuple(sorted((i,(i+1)%n))) for i in range(n)}
        assert boundary <= edges.keys()
        assert all(cnt==(1 if ij in boundary else 2) for ij,cnt in edges.items())
        chords=sorted(set(edges)-boundary)
        assert len(chords)==n-3
        for j,(a0,b0) in enumerate(chords):
            for c0,d0 in chords[:j]:
                assert not (a0<c0<b0<d0 or c0<a0<d0<b0)
        for i,j in chords:
            assert all(not (p[i][ax]==p[j][ax]==v0)
                       for ax in (0,1) for v0 in (0,1))
    Xdev=(2*t,-t)
    assert orient(d,q,Xdev)==0
    assert s.expand(t+qp[1]-(q[0]-t))==0
    assert all(s.expand(v-len2)==0 for v,len2 in [
      (sq(A,X),AX),(sq(a,Y),AY),(sq(a,B),AB),(sq(a,d),AD),(sq(d,B),BD),
      (sq(X,Y),XY),(sq(a,c),AC),(sq(a,B)+t*t,BX),(sq(Xdev,d),DX),
      (sq(X,b),BX),(sq(a,X),AX)])

if __name__=='__main__':
 verify_nets()
 ans=[]
 for typ,params,lo,hi in [
  ('L',(AB,AD,AX,AY,BD,XY,BX),R(1,6),R(1,2)),
  ('S',(AX,AY,DX,BX,AC,BD,AD),R(0),R(1,6))]:
  print(typ,flush=True)
  ans.append(cad(*build(*params),lo,hi))
 assert ans[0][0][0]>ans[1][0][1]
 assert [[row[3] for row in entry[1]] for entry in ans]==[[1]*5+[-1]*4,[1]*6+[-1]]
 for entry,lo,hi in zip(ans,['0.05584679309','0.04901156362'],['0.05584679310','0.04901156363']):
  assert F(lo)**2 < entry[0][0] <= entry[0][1] < F(hi)**2
 print('Exact verification passed.')
