#!/usr/bin/env python3
"""Exact unit-side equilateral-triangle fold bound 159/10000.
Every arithmetic operation in the coverage/upper-bound test is rational.
"""
from itertools import combinations
import sympy as s

t=s.symbols('t')
Q=s.Rational

def c(z):return s.cancel(z)
def add(a,b):return tuple(c(x+y) for x,y in zip(a,b))
def sub(a,b):return tuple(c(x-y) for x,y in zip(a,b))
def mul(a,z):return tuple(c(x*z) for x in a)
def dot(a,b):return c(a[0]*b[0]+Q(3,4)*a[1]*b[1])
def cr(a,b):return c(a[0]*b[1]-a[1]*b[0])
def ori(a,b,p):return cr(sub(b,a),sub(p,a))
def lerp(a,b,u):return add(a,mul(sub(b,a),u))
CORNERS=((s.S(0),s.S(0)),(s.S(1),s.S(0)),(Q(1,2),s.S(1)))
def bd(a,b,v):return lerp(CORNERS[a],CORNERS[b],v)

# Coordinates (x, y/(sqrt(3)/2)); oriented seam (i,j,k,l) matches i~k, j~l.
P=(bd(0,1,t),bd(0,1,2*t),CORNERS[1],bd(1,2,2*t),bd(1,2,t+Q(1,2)),
   CORNERS[2],bd(2,0,2*t),CORNERS[0])
PY=(CORNERS[0],bd(0,1,Q(1,2)),CORNERS[1],bd(1,2,t/2),bd(1,2,t),
    CORNERS[2],bd(2,0,t/2),bd(2,0,t))
IL=(3,0,1,2,4,2,1,0)
IY=(0,1,0,2,0,3,4,3)
SL=((0,1,0,7),(1,2,7,6),(2,3,6,5),(3,4,5,4))
SY=((0,1,2,1),(2,3,4,3),(4,5,0,7),(5,6,7,6))
BR=((1,2,7,6),)
BL=((7,6,1,2),)
YQ=((0,7,4,5),)
Y2=((2,1,0,1),(0,7,4,5))
Y1=((2,1,0,1),)

# Every tuple names its physical initial and final vertex representatives.
PATH_COMMON=[(1,6),(1,4),(6,4),(3,0,BR),(7,0),(6,5),(3,4)]
PATH=[
   PATH_COMMON+[(1,3,BL),(0,4,BL)],
   PATH_COMMON+[(6,0),(0,4,BL)],
   PATH_COMMON+[(6,0),(1,3)],
]
YCOMMON=[(1,3),(1,7),(4,3),(5,6)]
YLOW=[
   YCOMMON+[(4,1),(4,7),(1,6,YQ),(3,7,Y2),(3,6,Y2)],
   YCOMMON+[(4,1),(4,7),(4,6),(1,6,YQ),(3,6,Y2)],
]
YHI=[
   YCOMMON+[(4,6),(1,6),(3,6),(2,1),(0,7)],
   YCOMMON+[(4,6),(1,6),(3,6),(0,7),(3,7,Y1)]
]

def norm(a):return dot(a,a)
def rigid(p,q,u,v):
    D,E=sub(q,p),sub(v,u)
    A=c(dot(D,E)/norm(E))
    # The sine divided by sqrt(3)/2 in these scaled coordinates.
    B=c(cr(E,D)/norm(E))
    M=s.Matrix([[A,-Q(3,4)*B],[B,A]])
    z=s.Matrix(p)-M*s.Matrix(u)
    return lambda x:tuple(c(a)for a in M*s.Matrix(x)+z)

# Geometry predicates stored as exact sign tests on rational functions of t.
def build(ps,I,seams,net):
    segs=[];sq={};positive=[];glue=[];bdr=[]
    def splitid(si,g):
        for i,(p,q,a,b) in enumerate(seams):
            if si in ((p,q,a,b),(a,b,p,q)):return (i,g)
            if si in ((q,p,b,a),(b,a,q,p)):return (i,1-g)
        raise ValueError(si)
    for e in net:
        p,q=e[:2];word=e[2]if len(e)==3 else ()
        i,j=sorted((I[p],I[q]))
        assert i!=j and (i,j) not in sq
        ids=[I[p],I[q]]
        if not word:
            segs.append((ps[p],ps[q],*ids))
            sq[i,j]=norm(sub(ps[p],ps[q]))
            for m,(a,b,d,f) in enumerate(seams):
                if {p,q}in ({a,b},{d,f}):bdr.append(m)
            continue
        maps=[lambda x:x]
        for a,b,d,f in word:
            M=rigid(ps[a],ps[b],ps[d],ps[f])
            prev=maps[-1]
            maps.append(lambda v,M=M,prev=prev:prev(M(v)))
        pa,pb=ps[p],maps[-1](ps[q]);line=sub(pb,pa)
        sq[i,j]=norm(line)
        left=ps[p];leftid=I[p];h0=s.S(0)
        for l,si in enumerate(word):
            a,b,d,f=si
            w0,w1=maps[l](ps[a]),maps[l](ps[b]);W=sub(w1,w0)
            den=cr(line,W)
            h=c(cr(sub(w0,pa),W)/den);g=c(cr(sub(w0,pa),line)/den)
            positive += [h-h0,1-h,g,1-g];h0=h
            tag=(i,j,l)
            right=lerp(ps[a],ps[b],g)
            segs.append((left,right,leftid,tag))
            left=lerp(ps[d],ps[f],g);leftid=tag
            glue.append(splitid(si,g))
        segs.append((left,ps[q],leftid,I[q]))
    assert len(sq)==9
    incident=[]
    for A,B,i,j in segs:
        positive.append(norm(sub(A,B)))
        # A direct side segment must lie in a single paired boundary subinterval.
        if isinstance(i,int) and isinstance(j,int):
            for P0,Q0 in zip(CORNERS,CORNERS[1:]+CORNERS[:1]):
                if ori(P0,Q0,A)==ori(P0,Q0,B)==0:
                    assert any(({A,B}=={ps[a],ps[b]}or {A,B}=={ps[d],ps[f]})
                               for a,b,d,f in seams)
        else:
            for P0,Q0 in zip(CORNERS,CORNERS[1:]+CORNERS[:1]):
                positive.append(ori(P0,Q0,lerp(A,B,Q(1,2))))
    assert len(bdr)==len(set(bdr))
    assert all(i not in bdr for i,g in glue)
    nonzero=[c(g-v)for (i,g),(j,v)in combinations(glue,2)if i==j]
    for (A,B,i,j),(U,V,k,l) in combinations(segs,2):
        d=[ori(A,B,U),ori(A,B,V),ori(U,V,A),ori(U,V,B)]
        w=[dot(sub(U,A),sub(U,B)),dot(sub(V,A),sub(V,B)),
           dot(sub(A,U),sub(A,V)),dot(sub(B,U),sub(B,V))]
        nm=[norm(sub(X,Y))for X,Y in ((A,U),(A,V),(B,U),(B,V))]
        eq=[i==k,i==l,j==k,j==l]
        incident.append((d,w,nm,eq))
    [ap]=set(combinations(range(5),2))-set(sq)
    a,b,h=[i for i in range(5)if i not in ap]
    get=lambda i,j:sq[tuple(sorted((i,j)))]
    g=c((get(a,b)+get(a,h)-get(b,h))/2)
    G=s.Matrix([[get(a,b),g],[g,get(a,h)]])
    dd=c(G.det());Gi=G.inv()
    pp=[];hh=[]
    for v in ap:
        rr=s.Matrix([(get(a,b)+get(a,v)-get(b,v))/2,
                     (get(a,h)+get(a,v)-get(h,v))/2])
        u,w=map(c,Gi*rr)
        pp.append((c(1-u-w),u,w))
        hh.append(c(get(a,v)-(rr.T*Gi*rr)[0]))
    disc=[c(u*u*hh[1]-v*v*hh[0])for u,v in zip(*pp)]
    E,F=c(dd*hh[0]),c(dd*hh[1])
    cap=Q(159,10000) if net==YHI[1] else Q(3,200)
    B=c(36*cap**2-E-F)
    return positive,nonzero,incident,dd,pp,hh,disc,B,c(B*B-4*E*F),ap

def polys(r):
    a,b=c(r).as_numer_denom()
    return [s.Poly(f,t).monic().as_expr()
       for u in (a,b)if u for f,k in s.factor_list(u,t)[1]]
def project(shape):
    a,b,ics,dd,pp,hh,disc,B,J,ap=shape
    return {f for e in [*a,*b,*[s1 for ds,ws,nm,eq in ics for s1 in [*ds,*ws,*nm]],
        dd,*pp[0],*pp[1],*hh,*disc,B,J]for f in polys(e)}
def sg(p,v):
    r=p.subs(t,v)
    assert r.is_Rational
    return int(s.sign(r))

def test(shape,x):
    a,b,ics,dd,pp,hh,disc,B,J,ap=shape
    if any(sg(p,x)!=1 for p in a) or any(sg(p,x)==0 for p in b):return False
    for ds,ws,nm,eq in ics:
        d0,d1,d2,d3=ss=[sg(f,x)for f in ds]
        if d0*d1<0 and d2*d3<0:return False
        if any(a0==0 and sg(w,x)<0 for a0,w in zip(ss,ws)):return False
        n0,n1,n2,n3=nn=[sg(r,x)for r in nm]
        if (n0==n3==0)or(n1==n2==0):return False
        if any(u==0 and not v for u,v in zip(nn,eq)):return False
    if any(sg(f,x)<=0 for f in [dd,*hh]):return False
    for u,v,d in zip(*pp,disc):
        a0,b0,k=sg(u,x),sg(v,x),sg(d,x)
        if a0>=0 and b0>=0:
            if not max(a0,b0)>0:return False
        elif a0<=0 and b0<=0:return False
        elif not a0*k>0:return False
    assert sg(B,x)==sg(J,x)==1, ("volume",x,ap)
    return True

def verify(description,ps,I,seams,nets,lo,hi):
    shapes=[build(ps,I,seams,G)for G in nets]
    fac={f for T in shapes for f in project(T)}
    cuts=[]
    for f in fac:
        g=s.Poly(f,t)
        brackets=g.intervals(inf=lo,sup=hi,eps=Q(1,10**12))
        assert len(brackets)==g.count_roots(lo,hi)
        for (a,b),m in brackets:
            assert m==1 and g.count_roots(a,b)==1
            if (a,b)in ((lo,lo),(hi,hi)):continue
            assert lo<a<=b<hi
            cuts.append((a,b,f))
    cuts.sort()
    assert all(cuts[i][1]<cuts[i+1][0] for i in range(len(cuts)-1))
    ranges=[(lo,lo,None)]+cuts+[(hi,hi,None)]
    seen=[]
    for (a,b,f),(u,v,gg) in zip(ranges,ranges[1:]):
        x=(b+u)/2
        eligible=tuple(j for j,T in enumerate(shapes) if test(T,x))
        assert eligible, (description,float(x),f,gg)
        if not seen or seen[-1][1]!=eligible:seen.append((f,eligible))
    print(description,len(cuts)+1,'cells',seen,flush=True)

if __name__=='__main__':
    verify('path',P,IL,SL,PATH,Q(0),Q(1,4))
    verify('Y-left',PY,IY,SY,YLOW,Q(0),Q(1,2))
    verify('Y-right',PY,IY,SY,YHI,Q(1,2),Q(1))


# The last Y interval gives the unique global maximum.
# The preceding checks now bound all other explicit nets by raw .015.
P0=s.Poly(96*t**6-517*t**5+1145*t**4-1322*t**3+799*t**2-228*t+24,t)
lo,hi=Q(2,3),Q(1)
[[[l,r],m]]=list(map(lambda a:[list(a[0]),a[1]],P0.intervals(inf=lo,sup=hi,eps=Q(1,10**17))))
assert P0.count_roots(lo,hi)==m==1
assert l>lo and r<hi
C=t*t*(2-t)*(2*t-1)/128
G=4*t*t-9*t+6
alpha=s.expand(2*((1-t)*s.diff(C,t)-2*C))
beta=s.expand(s.diff(C*G,t))
qr=s.Poly(s.expand(alpha*alpha*G-beta*beta),t).exquo(P0)
assert qr.count_roots(lo,hi)==0

def signrad(a,b,c):
    assert c>0
    aa,bb=int(s.sign(a)),int(s.sign(b))
    if min(aa,bb)>=0:return max(aa,bb)
    if max(aa,bb)<=0:return min(aa,bb)
    return aa*int(s.sign(a*a*c-b*b))
assert signrad(alpha.subs(t,lo),beta.subs(t,lo),G.subs(t,lo))==1
assert signrad(alpha.subs(t,hi),beta.subs(t,hi),G.subs(t,hi))==-1
from fractions import Fraction as F
from math import isqrt
def ff(z):return F(int(s.numer(z)),int(s.denom(z)))
SCALE=10**13
def sqb(z):
    w=isqrt(z.numerator*SCALE*SCALE//z.denominator)
    return F(w,SCALE),F(w+1,SCALE)
def plus(A,B):return A[0]+B[0],A[1]+B[1]
def mm(A,B):
    L=[u*v for u in A for v in B]
    return min(L),max(L)
def horner(P,a,b):
    I=(F(0),F(0))
    for co in s.Poly(P,t).all_coeffs():I=plus(mm(I,(a,b)),(ff(co),ff(co)))
    return I
assert F(3,200)**4<F(53,1000)**4*F(3,16)**3
assert F(1,216)**2/3 < F(53,1000)**4
ci=horner(C,ff(l),ff(r));gi=horner(G,ff(l),ff(r))
vr=mm((sqb(ci[0])[0],sqb(ci[1])[1]),
      plus((2*(1-ff(r)),2*(1-ff(l))),(sqb(gi[0])[0],sqb(gi[1])[1])))
a0,b0=vr[0]/6,vr[1]/6
assert F(5574488,10**8)**4*F(3,16)**3<a0**4
assert b0**4<F(5574490,10**8)**4*F(3,16)**3
print('Exact triangle global maximum:',l,r,(float(a0),float(b0)),flush=True)
