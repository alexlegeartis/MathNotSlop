#!/usr/bin/env python3
"""Exact interval certificate for a uniform bound on perimeter-halved hexagon folds.

SciPy proposes points and inverse matrices only. All proof predicates below
are checked with dyadic intervals having 100 fractional bits and outward
integer rounding. No numerical root, numerical determinant, or floating-point
comparison certifies a statement.
"""
import math
import sys
from fractions import Fraction
from itertools import combinations
N=1<<100
THREE_QUARTERS=Fraction(3,4)
ONE_QUARTER=Fraction(1,4)
CAP=Fraction(7,40)

class Fail(Exception): pass

class I:
    __slots__=('lo','hi')
    def __init__(self,x=0):
        if isinstance(x,I):
            self.lo,self.hi=x.lo,x.hi
        elif isinstance(x,int):
            self.lo=self.hi=x*N
        else:
            p=Fraction(x)*N
            self.lo=p.numerator//p.denominator
            self.hi=-(-p.numerator//p.denominator)
    @classmethod
    def raw(cls,l,h):
        z=object.__new__(cls);z.lo,z.hi=l,h;return z
    def __add__(self,y):
        if isinstance(y,D):return NotImplemented
        y=I(y);return I.raw(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):return I.raw(-self.hi,-self.lo)
    def __sub__(self,y):
        if isinstance(y,D):return NotImplemented
        return self+-I(y)
    def __rsub__(self,y):return I(y)+-self
    def __mul__(self,y):
        if isinstance(y,D):return NotImplemented
        y=I(y);v=[a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I.raw(min(v)//N,-(-max(v)//N))
    __rmul__=__mul__
    def __truediv__(self,y):
        if isinstance(y,D):return NotImplemented
        y=I(y)
        if y.lo<=0<=y.hi:raise Fail('denom')
        v=[(a*N,b)for a in(self.lo,self.hi)for b in(y.lo,y.hi)]
        return I.raw(min(a//b for a,b in v),max(-(-a//b) for a,b in v))
    def __rtruediv__(self,y):return I(y)/self
    def __pow__(self,n):
        if n==0:return I(1)
        if n==1:return self
        if n==2:
            lo=self.lo*self.lo;hi=self.hi*self.hi
            return I.raw((0 if self.lo<=0<=self.hi else min(lo,hi))//N,-(-max(lo,hi)//N))
        return self**2*self**(n-2)
    def absup(self):return max(abs(self.lo),abs(self.hi))
    def midpoint(self):return (self.lo+self.hi)/(2*N)
    def strictly_inside(self,y):return y.lo<self.lo and self.hi<y.hi
    def __repr__(self):return f'[{self.lo/N},{self.hi/N}]'
def irt(x):
    if isinstance(x,D):return dsqrt(x)
    x=I(x)
    if x.lo<=0:raise Fail('sqrt')
    L=math.isqrt(x.lo*N)
    H=math.isqrt(x.hi*N)
    return I.raw(L,H+(H*H!=x.hi*N))

class D:
    __slots__=('v','g')
    def __init__(self,v,g=None):
        if isinstance(v,D):
            self.v,self.g=v.v,v.g
        else:
            self.v=I(v);self.g=tuple(map(I,g)) if g is not None else (I(0),)*4
    def __add__(self,y):
        y=D(y);return D(self.v+y.v,tuple(a+b for a,b in zip(self.g,y.g)))
    __radd__=__add__
    def __neg__(self):return D(-self.v,tuple(-a for a in self.g))
    def __sub__(self,y):return self+-D(y)
    def __rsub__(self,y):return D(y)+-self
    def __mul__(self,y):
        y=D(y);return D(self.v*y.v,tuple(a*y.v+b*self.v for a,b in zip(self.g,y.g)))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=D(y);v=self.v/y.v
        return D(v,tuple((a-v*b)/y.v for a,b in zip(self.g,y.g)))
    def __rtruediv__(self,y):return D(y)/self
    def __pow__(self,n):
        if n==0:return D(1)
        return D(self.v**n,tuple(n*a*self.v**(n-1) for a in self.g))
def dsqrt(x):
    v=irt(x.v);return D(v,tuple(a/(2*v)for a in x.g))
def mix(t,pars):
    return [D(x,[int(i==j) for j in range(4)])for i,x in enumerate([t,*pars])]
def point(x):return I.raw(x,x)
def rs(x):return point(round(float(x)*N))
def val(x):return x.v if isinstance(x,D) else x

def expr(t,x,right,sqrt):
    a,d,e=x
    b=1-2*t
    R=t*t-t+1
    p=(4*t*t-3*t+2)/2
    j=(4*t**3-5*t*t+4*t-2)/4
    z=sqrt(THREE_QUARTERS-b*b*a*a)
    c=-sqrt(R/4-t*t*e*e)
    k=(e+b*d)/c
    w=sqrt(R*(3-k*k/4))
    u=(j-t*t*b*a*d)/p
    v=(R/2+b*u/2-t*b*a*(d-a))/z
    q=R*(4*t*t-t+1)/2
    C0=R*(64*t**4-96*t**3+116*t*t-52*t+23)/16
    T=b*b*a*d-p*k*e
    g1=u*u+t*t*(d-a)**2+v*v-R
    g2=C0-2*q*T+t*t*T*T+p*p*e*e
    U=(-2*c-k*t*e,-2*t*e+k*c,-w)
    W=(-b/2,b*a,z)
    B=(u,t*(d-a),v)
    if right:
        g3=-(2*t*t-t+1)/2-u/2+t*a*(d-a)+2*u*u-u*t*k*e+t*(d-a)*(e+d)-2*t*t*a*d
        g3-=v*b*(v*v+2*t*t*a*a-(t*t-3*t+3)/4)/(t*t*(w+z))
    else:
        g3=sum(i*j for i,j in zip(B,U))+R
    A=(p,a,t*z)
    E=(p+b*u,d,t*z+b*v)
    F=(b*c,e,t*z+b*v+t*w)
    vs=[A,E,F,rot(A),rot(E),rot(F),(R,0,0),(-R,0,0)]
    return (g1,g2,g3),(p,R,b,u,v,w,z,c,k,q,T,W,B,U,vs)
def rot(P):return (-P[0],-P[1],P[2])
def perm(v):return (v+3)%6 if v<6 else (13-v)
def sub(X,Y):return tuple(i-j for i,j in zip(X,Y))
def mul(s,X):return tuple(s*i for i in X)
def det(X,Y,Z):
    a,b,c=X;d,e,f=Y;g,h,i=Z
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def parity(a,b):
    p=[b.index(x) for x in a]
    return (-1)**sum(u>v for u,v in combinations(p,2))

faces=[(6,3,1),(6,7,3),(6,0,7),(0,4,7),(0,5,4),(3,2,1),(1,0,6),(0,1,5),(5,2,4),(4,3,7),(3,4,2),(2,5,1)]
orbits=[]
for face in faces:
    for l in range(8):
        if l in face:continue
        V=(*face,l)
        for ident,reps in enumerate([(6,0,7,3),(5,2,1,4),(0,1,2,5),(6,0,1,5)]):
            VV=tuple(map(perm,V))
            if set(V)==set(reps):
                orbits.append((ident,parity(V,reps),V));break
            if set(VV)==set(reps):
                orbits.append((ident,parity(VV,reps),V));break
        else: orbits.append((4,1,V))
nd={}
for ident,sign,V in orbits:nd[ident]=nd.get(ident,0)+1
assert nd=={4:48,0:2,3:4,2:4,1:2},nd
assert all(sgn==-1 for j,sgn,_ in orbits if j==3)

def positivity(T,x,right,derivative=None):
    p,R,b,u,v,w,z,c,k,q,Q,W,B,U,vs=expr(T,x,right,irt)[1]
    # The squared coordinate equation recovers the negative branch.
    if val(q-T*T*Q).lo<=0:raise Fail('branch')
    a,d,e=x
    W0=(-b/2,a,z)
    P=(c,T*e,0)
    v0=det(W0,(-2*R,0,0),rot(W0))
    v1=det(P,U,rot(U))
    v2=det((u,d-a,v),(b*c-p,b*(e-a),b*v+T*w),(-2*c,-2*e,0))
    v3=det(W,B,mul(-1,U))
    use=(v0,v1,v2,v3)
    for ident,sign,order in orbits:
        if ident==4:
            X,Y,Z,W0=[vs[i]for i in order]
            dv=det(sub(Y,X),sub(Z,X),sub(W0,X))
        else:
            if ident==3 and derivative is not None:continue
            dv=sign*use[ident]
        if val(dv).lo<=0:raise Fail('facet'+str(ident))
    if derivative is not None:
        va=v3.g[0]+sum(i*j for i,j in zip(v3.g[1:],derivative))
        if va.hi>=0:raise Fail('derivative')
    return -(T*b)*sum(det(*(vs[u] for u in f))for f in faces)/(6*R*irt(R))

def matvec(M,V):return [sum(a*b for a,b in zip(row,V)) for row in M]
def matmul(M,J):return list(map(list,zip(*[matvec(M,c)for c in zip(*J)])))
def getj(out):return [D(i).g[1:]for i in out]
def gett(out):return [D(i).g[0]for i in out]
def dif(t,x,side):
    T,*X=mix(t,x);out,_=expr(T,X,side,irt);return out
a0=math.sqrt(2/3)
e0=-5*math.sqrt(6)/6+math.sqrt(201)/12
d0=-2*math.sqrt(6)/3-e0
G0=[a0,d0,e0]
def apf(t,side,x):
    try:return expr(t,x,side,math.sqrt)[0]
    except ValueError:return [100]*3
def optimize(t,side,x):
    from scipy.optimize import root
    out=root(lambda z:apf(t,side,z),x,tol=1e-11)
    if max(map(abs,apf(t,side,out.x)))>1e-9:
        raise Fail('numeric proposal')
    return out.x
def check_cell(lo,hi,xc,yc):
    assert 0<=lo<hi<=N//2 and len(xc)==3 and len(yc)==9
    T=I.raw(lo,hi);mid=point((lo+hi)//2);delta=T-mid
    side=lo>=N//4
    if not side and hi>N//4: raise Fail('partition')
    x0=list(map(point,xc))
    Y=[[point(yc[3*i+j]) for j in range(3)] for i in range(3)]
    df=dif(mid,x0,side)
    zz=det(*Y)
    assert not(zz.lo<=0<=zz.hi)
    ft=gett(dif(T,x0,side))
    step=[-a-b*delta for a,b in zip(matvec(Y,[f.v for f in df]),matvec(Y,ft))]
    rd=[max(N//10**13,s.absup()*3//2+N//10**14) for s in step]
    box=[I.raw(v.lo-r,v.hi+r)for v,r in zip(x0,rd)]
    JJ=dif(T,box,side)
    matrix=matmul(Y,getj(JJ))
    H=[[int(i==j)-x for j,x in enumerate(row)]for i,row in enumerate(matrix)]
    q=max(sum(el.absup()for el in row)for row in H)
    if q>=N:raise Fail('contraction')
    K=matvec(H,[I.raw(-r,r)for r in rd])
    if any(not (v+w).strictly_inside(I.raw(-r,r)) for v,w,r in zip(step,K,rd)):
        raise Fail('inclusion')
    derivative=None
    if lo==0:
        a=irt(I(Fraction(2,3)))
        e=-5*irt(I(6))/6+irt(I(201))/12
        d0=-2*irt(I(6))/3-e
        assert all(a.strictly_inside(b) for a,b in zip((a,d0,e),box))
        eta=[-v for v in matvec(Y,gett(JJ))]
        ec=[rs(x.midpoint())for x in eta]
        er=[x+y-z for x,y,z in zip(eta,matvec(H,ec),ec)]
        dr=-(-max(r.absup()for r in er)*N//(N-q))
        derivative=[r+I.raw(-dr,dr)for r in ec]
        TT,*XX=mix(T,box)
        V=positivity(TT,XX,side,derivative)
    else:
        V=positivity(T,box,side)
    if val(V).hi>=I(CAP).lo:raise Fail('volume')
    return val(V).hi

def Mnormalize(lo,hi,guess):
    import numpy as np
    mid=point((lo+hi)//2)
    side=lo>=N//4
    xf=optimize(mid.midpoint(),side,guess)
    x0=list(map(rs,xf))
    df=dif(mid,x0,side)
    Y=[[rs(q)for q in row]for row in np.linalg.inv([[x.midpoint() for x in a]for a in getj(df)])]
    xc=tuple(v.lo for v in x0)
    yc=tuple(v.lo for row in Y for v in row)
    v=check_cell(lo,hi,xc,yc)
    return xf,v,lo,hi,xc,yc

def run(emit=False):
    global COUNT,SPLITS,MAX,BLOCKS
    COUNT,SPLITS,MAX=0,0,0
    BLOCKS=[]
    x=G0
    stack=[(N//4,N//2),(0,N//4)]
    fails={}
    while stack:
        lo,hi=stack.pop()
        try:
            x,v,lo,hi,xc,yc=Mnormalize(lo,hi,x)
        except Fail as exc:
            reason=str(exc);fails[reason]=fails.get(reason,0)+1
            m=(lo+hi)//2
            if hi-lo<N//2**28:
                raise RuntimeError(lo/N,hi/N,reason,fails,x)
            stack += [(m,hi),(lo,m)]
            SPLITS+=1
            continue
        MAX=max(MAX,v)
        COUNT+=1
        BLOCKS.append((lo,hi,xc,yc))
        if not emit and COUNT%100==0:print('progress',COUNT,hi/N,MAX/N,fails,flush=True)
    assert len(BLOCKS)==COUNT
    assert BLOCKS[0][0]==0 and BLOCKS[-1][1]==N//2
    assert all(a[1]==b[0] for a,b in zip(BLOCKS,BLOCKS[1:]))
    print('EXACT PASS:',COUNT,SPLITS,'dyadic cells; raw-volume upper enclosure',MAX/N, 
          'exact numerator',MAX,'over',N,fails,file=sys.stderr if emit else sys.stdout,flush=True)
    if emit:
        for L,R,X,Y in BLOCKS:
            print(*[format(v,'x')for v in (L,R,*X,*Y)])


def verify_static():
    Q=Fraction
    H=[(Q(1),Q(0)),(Q(1,2),Q(1)),(Q(-1,2),Q(1)),(Q(-1),Q(0)),
       (Q(-1,2),Q(-1)),(Q(1,2),Q(-1))]
    def add(A,B):return tuple(a+b for a,b in zip(A,B))
    def dot(A,B):return A[0]*B[0]+Q(3,4)*A[1]*B[1]
    def norm(A):return dot(A,A)
    def cross(A,B):return A[0]*B[1]-A[1]*B[0]
    def ori(A,B,C):return cross(sub(B,A),sub(C,A))
    def bd(s):
        s=Q(s)%6; i=int(s)
        return add(H[i],mul(s-i,sub(H[(i+1)%6],H[i])))
    def testplan(segs):
        for (A,B),(C,D) in combinations(segs,2):
            x,y,u,v=ori(A,B,C),ori(A,B,D),ori(C,D,A),ori(C,D,B)
            assert not (x*y<0 and u*v<0)
            assert not any(o==0 and dot(sub(c,a),sub(c,b))<0 for o,a,b,c in
                           [(x,A,B,C),(y,A,B,D),(u,C,D,A),(v,C,D,B)])
            assert (A,B) not in ((C,D),(D,C))
    def tet(edges,squared):
        segs=[tuple(map(bd,edge))for edge in edges]
        testplan(segs)
        lens=[norm(sub(*v)) for v in segs]
        def ll(u,v):return lens[list(combinations(range(4),2)).index(tuple(sorted((u,v))))]
        G=[[(ll(0,u)+ll(0,v)-(ll(u,v)if u!=v else 0))/2 for v in range(1,4)]for u in range(1,4)]
        assert G[0][0]>0 and G[0][0]*G[1][1]-G[0][1]**2>0
        assert det(*G)==36*squared
    # Nonpath Y trees: edges in order AB,AC,AD,BC,BD,CD, arclength on the original sheet.
    tet([(Q(1,2),Q(3,2)),(Q(1,2),5),(Q(1,2),4),(Q(3,2),3),(Q(3,2),4),(3,4)],Q(1,32))
    tet([(Q(1,2),2),(Q(1,2),5),(Q(1,2),Q(9,2)),(2,4),(2,Q(9,2)),(4,Q(9,2))],Q(5,256))
    # I tree: direct edges AB,AC,AD,BC,CD; BD crosses the middle of glued seam.
    A,B,C,D=map(bd,[Q(1,2),Q(3,2),Q(7,2),Q(9,2)])
    P,Q0=map(bd,[Q(5,2),Q(11,2)])
    shift=sub(P,Q0)
    Dav=add(D,shift)
    assert P==mul(Q(1,2),add(B,Dav))
    assert norm(sub(B,Dav))==norm(sub(A,C))==3
    assert norm(sub(A,B))==norm(sub(C,D))==Q(3,4)
    assert norm(sub(A,D))==norm(sub(B,C))==Q(9,4)
    testplan([(A,B),(A,C),(A,D),(B,C),(C,D),(B,P),(D,Q0)])
    # Oriented facets give a closed sphere and two appearances of every edge.
    edgecounts={}
    for i,j,k in faces:
        for a,b in ((i,j),(j,k),(k,i)):
            edgecounts[a,b]=edgecounts.get((a,b),0)+1
    assert len(edgecounts)==36 and all(cn==edgecounts.get((b,a))==1 for (a,b),cn in edgecounts.items())
    # All squared lengths are degree-two polynomials on 0<t<1/2. Direct checks at
    # three distinct rational values prove the length identities in the table.
    for t in map(Q,('1/8','1/4','3/8')):
        rp=[bd(2*t-i)for i in range(6)]+[bd(t),bd(3+t)]
        sd=[bd(i) for i in range(6)]
        ears=[(rp[1],sd[0],rp[6]),(rp[0],sd[1],rp[5]),(rp[5],sd[2],rp[4]),
              (rp[4],sd[3],rp[7]),(rp[3],sd[4],rp[2]),(rp[2],sd[5],rp[1])]
        xy=[tuple(rp[j]for j in f)for f in faces[:6]]+ears
        ll={}
        for f,V in zip(faces,xy):
            assert ori(*V)>0
            for i,j in combinations(range(3),2):
                label=tuple(sorted((f[i],f[j])))
                length=norm(sub(V[i],V[j]))
                assert ll.get(label,length)==length
                ll[label]=length
        L=4*t*t-2*t+1;R=t*t-t+1;b=1-2*t
        table={(0,1):b*b,(0,4):3*L,(0,5):L,(0,6):t*t,(0,7):9*t*t-6*t+4,
               (1,2):L,(1,5):4*t*t,(1,6):3*t*t-3*t+1,(2,5):b*b,(6,7):4*R}
        assert all(ll[ij]==sq==ll[tuple(sorted(map(perm,ij)))] for ij,sq in table.items())
    assert CAP**2<Q(1,32) and Q(5,256)<Q(1,32)
    assert Q(1,32)**2<Q(423,10000)**4*Q(27,4)**3

def replay(source):
    verify_static()
    end=0
    maxi=0
    cnt=0
    for row in source:
        if not row.strip(): continue
        vals=list(map(lambda x:int(x,16),row.split()))
        assert len(vals)==14
        lo,hi=vals[:2]
        assert lo==end
        maxi=max(maxi,check_cell(lo,hi,vals[2:5],vals[5:]))
        cnt+=1
        end=hi
    assert end==N//2 and cnt>0
    assert CAP**4<Fraction(43,1000)**4 * Fraction(27,4)**3
    print("EXACT REPLAY PASSED",cnt,"cells; enclosure",str(Fraction(maxi,N)))

if __name__=='__main__':
    if len(sys.argv)>2:
        raise SystemExit("Usage: hex_cert.py [manifest | --emit]")
    if len(sys.argv)==2 and sys.argv[1]!='--emit':
        if sys.argv[1]=='-':
            replay(sys.stdin)
        else:
            with open(sys.argv[1]) as source:
                replay(source)
    else:
        run(len(sys.argv)==2)
