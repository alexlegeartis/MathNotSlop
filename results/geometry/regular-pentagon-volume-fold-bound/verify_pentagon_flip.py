
import sympy as s
t,x=s.symbols('t x')
q=s.sqrt(5)
a=(q-1)/4;b=-(q+1)/4
Q=s.Rational
c=s.expand
cs=(1,a,b,b,a)
def dir_(i,z):
    p=[s.S(0)]*5
    p[i%5]=1-z;p[(i+1)%5]=z;return s.Matrix(p)
p=[dir_(0,t),dir_(0,2*t),dir_(1,0),dir_(1,2*t),dir_(2,0),
   dir_(2,2*t),dir_(2,t+Q(1,2)),dir_(3,0),dir_(3,2*t),dir_(4,0),
   dir_(4,2*t),dir_(0,0)]
G0=s.Matrix([[cs[(i-j)%5] for j in range(5)] for i in range(5)])
def d2(i,j):
    v=p[i]-p[j];return c((v.T*G0*v)[0])
paths={(0,1):(11,10),(0,3):(1,5),(0,4):(1,3),(0,5):(11,0),(0,6):(1,6),
       (1,2):(10,8),(1,4):(10,9),(1,5):(10,0),(2,3):(8,7),(2,4):(8,9),
       (2,5):(8,0),(2,6):(8,6),(3,4):(5,3),(3,6):(7,6),(5,6):(0,6)}
L={key:d2(*v) for key,v in paths.items()}
L[4,5]=c(2*(1-a)*((1+(3*a-2)*t)**2+9*(1-a*a)*t*t))
L[0,2]=x
def det(D,i,j,k,m):
    l=lambda a,b:D[tuple(sorted((a,b)))] if a!=b else s.S(0)
    order=(j,k,m)
    G=s.Matrix([[(l(i,u)+l(i,v)-l(u,v))/2 for v in order]for u in order])
    return c(G.det())
def pol(ring):
    return [det(L,0,2,a,b) for a,b in zip(ring,ring[1:]+ring[:1])]
def upper(P):
    A,B,C=s.Poly(P,x).all_coeffs()
    return c(C-B*B/(4*A)),A,B,C
p3=det(L,1,2,4,5)
big=pol([1,4,3,6,5])
small=pol([4,3,6,5])

from sympy.polys.rings import ring
from sympy.polys.domains import QQ
R,tt,xx=ring("t,x",QQ.algebraic_field(q))
def r(s0):return R.from_expr(s0)
D0={k:r(v) for k,v in L.items()}
def D(i,j):return D0[tuple(sorted((i,j)))]
def make(ring):
    Aj=[];Cj=[];Dj=[];delta=[]
    for i in ring:
        a,b=D(0,i),D(2,i)
        delta.append(a-b)
        Aj.append(4*xx*a-(xx+a-b)**2)
    for j in range(len(ring)):
        k=(j+1)%len(ring)
        Cj.append((Aj[j]+Aj[k]+(delta[j]-delta[k])**2-4*xx*D(ring[j],ring[k]))/2)
        Dj.append(Aj[j]*Aj[k]-Cj[-1]**2)
    return Aj,Cj,Dj

def simplify(P,fs):
    for i,f in enumerate(fs):
        if f.is_zero or f.is_ground:continue
        e=0
        while True:
            a,b=P.div(f)
            if not b.is_zero:break
            P=a;e+=1
        print('removed',i,e,flush=True)
    return P

def make4():
    A,C,D=make([4,3,6,5])
    U=A[3]*C[0]*C[1]-A[1]*C[2]*C[3]
    X=A[3]**2*D[0]*D[1];Y=A[1]**2*D[2]*D[3]
    return simplify((U**2-X-Y)**2-4*X*Y,[xx,*A])
L0=L.copy()
def dotfrom(a,b,c):
    return c0((L0[tuple(sorted((a,b)))]+L0[tuple(sorted((a,c)))]-
                  L0[tuple(sorted((b,c)))])/2)
c0=lambda u:s.cancel(u,extension=q)
p1,p2,p3,p4,p5=1,2,3,4,5
M=s.Matrix([[L0[1,4],dotfrom(4,1,5)],[dotfrom(4,1,5),L0[4,5]]])
v=s.Matrix([dotfrom(4,0,1),dotfrom(4,0,5)])
w=s.Matrix([dotfrom(4,2,1),dotfrom(4,2,5)])
a=s.Matrix([c0(z)for z in M.inv()*v])
print('quad flat offset',c0(L0[0,4]-(v.T*a)[0]),flush=True)

rt=c0(L0[2,4]+L0[0,4]-2*(a.T*w)[0])
n,d=map(r,rt.as_numer_denom())
assert s.cancel(a[0]+s.Rational(1,2))==0 and a[1]==1
Qp=make4()
p=R.zero
deg=Qp.degree(xx)
for (i,j),v in Qp.items():p+=v*(tt**i)*n**j*d**(deg-j)
facs=s.factor_list(p.as_expr(),t,extension=q)[1]
P,=[g for g,m in facs if s.degree(g,t)==14]
PN=s.Poly(s.expand(P*P.xreplace({q:-q})),t)
aa,bb=Q(757,10000),Q(7571,100000)
R0=PN.intervals(inf=aa,sup=bb,eps=Q(1,10**20))
[((ell,rr),m)]=R0
assert PN.count_roots(aa,bb)==m==1 and ell<rr

from fractions import Fraction as F
from math import isqrt
SCALE=10**26
RQ=F(5)
h=isqrt(5*SCALE*SCALE)
QX=(F(h,SCALE),F(h+1,SCALE));assert QX[0]**2<5<QX[1]**2
def ff(q):return F(int(s.numer(q)),int(s.denom(q)))
class I(tuple):
    def __new__(cls,a,b=None):
        if type(a)==I and b is None:return a
        return super().__new__(cls,(F(a),F(a)if b is None else F(b)))
    def __add__(a,b):
        b=I(b);return I(a[0]+b[0],a[1]+b[1])
    __radd__=__add__
    def __neg__(a):return I(-a[1],-a[0])
    def __sub__(a,b):return a+-I(b)
    def __rsub__(a,b):return I(b)+-a
    def __mul__(a,b):
        b=I(b)
        p=[x*y for x in a for y in b]
        return I(min(p),max(p))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=I(b);assert b[0]*b[1]>0
        return a*I(1/b[1],1/b[0])
    def sqrt(a):
        assert a[0]>0
        def rt(v):return isqrt(v.numerator*SCALE*SCALE//v.denominator)
        return I(F(rt(a[0]),SCALE),F(rt(a[1])+1,SCALE))
    def sgn(a):return 1 if a[0]>0 else -1 if a[1]<0 else 0
def coeff(w):
    w=s.expand(w)
    x,y=w.coeff(q,0),w.coeff(q,1)
    assert x.is_Rational and y.is_Rational and s.expand(w-x-y*q)==0
    return I(ff(x))+I(*QX)*ff(y)
def eva(p,tv):
    h=I(0)
    for v in s.Poly(p,t).all_coeffs():h=h*tv+coeff(v)
    return h
assert eva(P,I(ff(aa))).sgn()*eva(P,I(ff(bb))).sgn()==-1
tv=I(ff(ell),ff(rr))
xv=eva(rt,tv);ax=xv.sqrt()
def ell2(i,j):return eva(L0[tuple(sorted((i,j)))],tv)
ring=[4,3,6,5]
zc=[(xv+ell2(0,i)-ell2(2,i))/(2*ax)for i in ring]
rs=[ell2(0,i)-z*z for i,z in zip(ring,zc)]
assert all(v[0]>0 for v in rs)
cs=[];sn=[]
for i in range(4):
    j=(i+1)%4
    Z=zc[i]-zc[j]
    C=(rs[i]+rs[j]+Z*Z-ell2(ring[i],ring[j]))/2
    cs.append(C);sn.append((rs[i]*rs[j]-C*C).sqrt())
U=rs[3]*cs[0]*cs[1]-rs[1]*cs[2]*cs[3]
X=rs[3]*sn[0]*sn[1];Y=rs[1]*sn[2]*sn[3]
# The real-equality norm admits U= +/- X +/- Y.
# Exclude the three signs other than U = X - Y.
assert all(f.sgn() for f in [U-X-Y,U+X+Y,U+X-Y])
# Ensure that equality of cosines really closes in the correct orientation.
assert (cs[0]*sn[1]+sn[0]*cs[1]).sgn()*(cs[2]*sn[3]+sn[2]*cs[3]).sgn()==-1
pt={0:(I(0),I(0),I(0)),2:(I(0),I(0),ax)}
u,v=rs[0].sqrt(),I(0)
for i in range(4):
    pt[ring[i]]=(u,v,zc[i])
    u,v=(cs[i]*u-sn[i]*v)/rs[i],(sn[i]*u+cs[i]*v)/rs[i]
# The exact flat relation throughout the solution family where x=rt(t).
pt[1]=tuple(u+2*(v-w)for u,v,w in zip(pt[4],pt[5],pt[0]))

def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])+
            a[1]*(b[2]*c[0]-b[0]*c[2])+
            a[2]*(b[0]*c[1]-b[1]*c[0]))
def tdet(i,j,k,l):
    return det3(*[tuple(x-y for x,y in zip(pt[q],pt[i]))for q in (j,k,l)])
facets=[(4,2,1),(5,1,2),(5,2,6),(3,6,2),(3,2,4),(0,3,4),(0,5,6),(0,6,3)]
for i,j,k in facets:
    sg={tdet(i,j,k,l).sgn()for l in range(7)if l not in [i,j,k]}
    assert len(sg)==1 and 0 not in sg
sg={tdet(0,4,5,l).sgn()for l in (2,3,6)}
assert len(sg)==1 and 0 not in sg
def vsub(a,b):return tuple(u-v for u,v in zip(a,b))
def vx(a,b):return (a[1]*b[2]-b[1]*a[2],a[2]*b[0]-b[2]*a[0],a[0]*b[1]-b[0]*a[1])
def vd(a,b):return sum(u*v for u,v in zip(a,b))
ref=vx(vsub(pt[4],pt[0]),vsub(pt[5],pt[0]))
for i,j,k in ((0,4,1),(4,1,5),(1,5,0),(5,0,4)):
    w0=vx(vsub(pt[j],pt[i]),vsub(pt[k],pt[i]))
    assert vd(ref,w0).sgn()==1
print('Certified square-free flip root isolator, incidence and strictness:',
      ell,rr,float(ell),flush=True)


def ev2(p, X,T):
    ans=I(0)
    for a in s.Poly(p,x).all_coeffs():ans=ans*X+eva(a,T)
    return ans
J=Qp.as_expr()
px=ev2(s.diff(J,x),xv,tv)
ft=ev2(s.diff(J,t),xv,tv)+px*eva(s.diff(rt,t),tv)
assert ft.sgn()*px.sgn()==-1
print('Analytic branch derivatives: signs Px, total F\\\':',px.sgn(),ft.sgn(),flush=True)


class Dual:
    def __init__(self,a,g=0):
        if isinstance(a,Dual):self.v,self.g=a.v,a.g
        else:self.v,self.g=I(a),I(g)
    def __add__(a,b):
        b=Dual(b)
        return Dual(a.v+b.v,a.g+b.g)
    __radd__=__add__
    def __neg__(a):return Dual(-a.v,-a.g)
    def __sub__(a,b):return a+-Dual(b)
    def __rsub__(a,b):return Dual(b)+-a
    def __mul__(a,b):
        b=Dual(b)
        return Dual(a.v*b.v,a.g*b.v+a.v*b.g)
    __rmul__=__mul__
    def __truediv__(a,b):
        b=Dual(b); v=a.v/b.v
        return Dual(v,(a.g-v*b.g)/b.v)
    def sqrt(a):
        v=a.v.sqrt()
        return Dual(v,a.g/(2*v))

def big(dT,dX,coords=False):
    X=Dual(xv,dX);ax=X.sqrt()
    def ell2(i,j):
        v=L0[tuple(sorted((i,j)))]
        return Dual(eva(v,tv),dT*eva(s.diff(v,t),tv))
    ring=[1,4,3,6,5]
    zc=[(X+ell2(0,i)-ell2(2,i))/(2*ax)for i in ring]
    rs=[ell2(0,i)-z*z for i,z in zip(ring,zc)]
    cs=[];sn=[]
    dTheta=I(0)
    for i in range(5):
        j=(i+1)%5
        Z=zc[i]-zc[j]
        C=(rs[i]+rs[j]+Z*Z-ell2(ring[i],ring[j]))/2
        S=(rs[i]*rs[j]-C*C).sqrt()
        cs.append(C);sn.append(S)
        dTheta+=(C.v*S.g-S.v*C.g)/(C.v*C.v+S.v*S.v)
    if not coords:return dTheta
    pt={0:(Dual(0),Dual(0),Dual(0)),2:(Dual(0),Dual(0),ax)}
    u,v=rs[0].sqrt(),Dual(0)
    for i in range(5):
        pt[ring[i]]=(u,v,zc[i])
        u,v=(cs[i]*u-sn[i]*v)/rs[i],(sn[i]*u+cs[i]*v)/rs[i]
    return pt
td=big(I(1),I(0))
xd=big(I(0),I(1))
assert xd.sgn()
xxs=-td/xd
for j,k,l,m in ((1,4,5,2),(1,5,4,2)):
    ptbig=big(I(1),xxs,True)
    h=det3(*[tuple(x-y for x,y in zip(ptbig[q],ptbig[0]))for q in (j,k,l)])
    side=det3(*[tuple(x-y for x,y in zip(ptbig[q],ptbig[0]))for q in (j,k,m)])
    assert h.g.sgn()*side.v.sgn()==1
print('Pentagonal bipyramid closes transversely and is convex on right.',flush=True)
