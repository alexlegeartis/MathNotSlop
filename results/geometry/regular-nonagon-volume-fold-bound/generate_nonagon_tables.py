#!/usr/bin/env python3
"""Exact intrinsic nonagon net and desingularized polynomial tables."""
import sympy as s, json,itertools as it
from collections import Counter
from fractions import Fraction as F
from functools import cmp_to_key

from sympy.polys.domains import QQ
from sympy.polys.rings import ring
u=s.Symbol('u')
K=QQ.algebraic_field(s.CRootOf(8*u**3-6*u+1,2)); C=K.from_sympy(K.ext.as_expr())
def sg(a):
    if not a: return 0
    A=[F(int(q.numerator),int(q.denominator))for q in a.to_list()]
    lo,hi=F(3,4),F(4,5)
    cubic=lambda z:8*z**3-6*z+1
    assert cubic(lo)<0<cubic(hi)
    while True:
        v,w=0,0
        for q in A:
            x=[v*lo,v*hi,w*lo,w*hi]
            v,w=min(x)+q,max(x)+q
        if v>0:return 1
        if w<0:return -1
        p=(lo+hi)/2
        if cubic(p)>0:hi=p
        else:lo=p
R,t=ring('t',K)
z=K.zero;o=K.one
kk=lambda k:K(k)
xx=[o,C];yy=[z,o]
for j in range(2,10):
 xx.append(2*C*xx[-1]-xx[-2]);yy.append(2*C*yy[-1]-yy[-2])
g=o-C*C
# Directed half-boundary pairs, labels 9,10 are the fixed points.
rr=[t]+[R(j)-t for j in range(1,5)]+[R(9-j)+t for j in range(5,9)]+[R(0),R(9)/2]
def bd(j,side):
    r=t+((-1)**side)*rr[j]
    v=r.evaluate(t,K(QQ(1,8)))
    k=next(k for k in range(-9,10)if sg(v-K(k))>=0 and sg(v-K(k+1))<0)
    w=r-R(k);k%=9
    return [(R(1)-w)*xx[k]+w*xx[k+1],(R(1)-w)*yy[k]+w*yy[k+1]]
faces=[tuple(f) for f in [[0,1,8],[0,1,9],[0,5,8],[0,5,10],[0,9,10],[1,2,3],[1,2,8],[1,3,4],[1,4,9],[2,3,7],[2,7,8],[3,4,6],[3,6,7],[4,5,6],[4,5,10],[4,9,10],[5,6,7],[5,7,8]]]
erecs={tuple(map(int,k.split(','))):v for k,v in {"0,1":[0,0],"0,5":[0,0],"0,8":[0,0],"0,9":[0,0],"0,10":[0,0],"1,2":[1,1],"1,3":[1,1],"1,4":[1,1],"1,8":[0,0],"1,9":[1,0],"2,3":[1,1],"2,7":[0,0],"2,8":[0,0],"3,4":[1,1],"3,6":[0,0],"3,7":[0,0],"4,5":[0,0],"4,6":[0,0],"4,9":[1,0],"4,10":[1,0],"5,6":[0,0],"5,7":[0,0],"5,8":[0,0],"5,10":[0,0],"6,7":[0,0],"7,8":[0,0],"9,10":[0,0]}.items()}
edges=sorted(erecs)
assert set(edges)==set(it.chain.from_iterable(it.combinations(y,2)for y in faces))
P=[]
for j in range(9):
 i=min(j,9-j)
 P.append([o-xx[i],yy[i],z])
P+=[[z,z,z],[o-xx[4],z,z]]
for j,p in enumerate(P): assert len(p)==3
idx={};xxi=[]
for j in range(11):
 for a in range(3):
  if (j<9 and j!=4) or (j==4 and a<2) or (j==10 and a==0):
    idx[j,a]=len(xxi);xxi.append((j,a))
L=[]
A=[]
for i,j in edges:
 a,b=erecs[i,j]
 f=bd(i,a);h=bd(j,b)
 d=(f[0]-h[0])**2+g*(f[1]-h[1])**2
 assert d.degree(t)<=2
 ll=[d.get((k,),z)for k in range(3)]
 assert ll[0]==(P[i][0]-P[j][0])**2+g*(P[i][1]-P[j][1])**2
 L.append(ll)
 row=[z]*27
 for k in range(3):
    v=2*[o,g,g][k]*(P[i][k]-P[j][k])
    if (i,k)in idx:row[idx[i,k]]+=v
    if (j,k)in idx:row[idx[j,k]]-=v
 A.append(row)
# Select independent planar rigidity rows with exact pivoting.
rref=[]
pivot=[]
for i,row in enumerate(A):
    b=row[:]
    for k,u0 in rref:
        v=b[k]
        if v:b=[x-v*y for x,y in zip(b,u0)]
    j=next((k for k,x in enumerate(b) if x),None)
    if j is not None:
        u0=b[j];rref.append((j,[x/u0 for x in b]));pivot.append(i)
rank=len(pivot);assert rank==19,rank
other=[i for i in range(27)if i not in pivot]
basis=[A[j][:]for j in pivot]
coef=[[o if i==j else z for j in range(rank)]for i in range(rank)]
jj=[]
for k in range(27):
    r=len(jj)
    ii=next((i for i in range(r,rank) if basis[i][k]),None)
    if ii is None:continue
    jj.append(k)
    basis[r],basis[ii]=basis[ii],basis[r];coef[r],coef[ii]=coef[ii],coef[r]
    v=basis[r][k]
    basis[r]=[x/v for x in basis[r]];coef[r]=[x/v for x in coef[r]]
    for i in range(rank):
       if i==r:continue
       v=basis[i][k]
       basis[i]=[a-v*b for a,b in zip(basis[i],basis[r])]
       coef[i]=[a-v*b for a,b in zip(coef[i],coef[r])]
assert len(jj)==rank
CC=[]
for i in other:
  a=[-sum((A[i][k]*coef[r][m]for r,k in enumerate(jj)),z)for m in range(rank)]
  v=[z]*27;v[i]=o
  for j,b in zip(pivot,a):v[j]=b
  assert all(not sum((v[e]*A[e][j]for e in range(27)),z)for j in range(27))
  assert not sum((v[e]*L[e][1]for e in range(27)),z)
  CC.append(v)
# F_j=C_j(h)+t T_j(h).
def add_eq(eq,v):
  for k,c in v.items():eq[k]=eq.get(k,z)+c
def mul_eq(eq,c):
  return {k:v*c for k,v in eq.items()if v*c}
def quad(e):
 i,j=edges[e]; xx={():-L[e][2]}
 for k,gg in enumerate([o,g,g]):
    u0,v0=idx.get((i,k),-1),idx.get((j,k),-1)
    if u0>=0:xx[u0,u0]=gg
    if v0>=0:xx[v0,v0]=gg
    if u0>=0 and v0>=0:xx[tuple(sorted([u0,v0]))]=-2*gg
 return xx
QQs=list(map(quad,range(27)))
eq=[]
for e in pivot:eq.append(({():-L[e][1],**{(i,):v for i,v in enumerate(A[e])if v}},QQs[e]))
for row in CC:
 Cj={}
 for e,c in enumerate(row):
   if c:add_eq(Cj,mul_eq(QQs[e],c))
 eq.append((Cj,{}))
def flat(p):
 c=[str(s.Rational(x.numerator,x.denominator))for x in p.to_list()[::-1]]
 return c+['0']*(3-len(c))
def export(q):return [[list(k),flat(v)]for k,v in sorted(q.items())if v]

oriented=[[0,1,8],[1,0,9],[0,8,5],[0,5,10],[9,0,10],[8,1,2],[1,9,4],[8,2,7],[10,5,4],[9,10,4],[5,8,7],[2,1,3],[1,4,3],[7,2,3],[3,4,6],[7,3,6],[4,5,6],[5,7,6]]
# In these coordinates the actual oriented determinant is g*t times this
# polynomial, with one further factor t if the t^0 polynomial vanishes.
def poly3(Pts,u0):
 # q0,q1,q2 three power-of-t slots; each sparse monomial in h uses sorted indices.
 poly=[{}, {}, {}]
 for rowperm in it.permutations(Pts):
    # Pts may not be numerically sorted: permutation sign relative to input.
    tau=tuple(Pts.index(i)for i in rowperm)
    parity=sum(tau[j]>tau[k]for j in range(3)for k in range(j+1,3))
    sg=(-1)**parity
    p,q,r=rowperm
    xm=(P[p][0]-P[u0][0],)
    ym=(P[q][1]-P[u0][1],)
    X=[(0,(),xm[0])]+[(1,(idx[i,0],),K(c))for i,c in ((p,1),(u0,-1))if(i,0)in idx]
    Y=[(0,(),ym[0])]+[(1,(idx[i,1],),K(c))for i,c in ((q,1),(u0,-1))if(i,1)in idx]
    Z=[(0,(idx[i,2],),K(c))for i,c in ((r,1),(u0,-1))if(i,2)in idx]
    for (i,a,A),(j,b,B),(k,c,C)in it.product(X,Y,Z):
       z0=tuple(sorted(a+b+c));poly[i+j+k][z0]=poly[i+j+k].get(z0,z)+sg*A*B*C
 return [{k:v for k,v in row.items()if v}for row in poly]
tests={}
for abc in oriented:
 for j in range(11):
    if j in abc:continue
    name=','.join(map(str,abc+[j]))
    poly=poly3(abc[1:]+[j],abc[0])
    while len(poly)>1 and not poly[0]:poly.pop(0)
    assert poly[0]
    tests[name]=[export(a)for a in poly]
vf=[]
for abc in oriented:
 if 9 in abc:continue
 poly=poly3(abc,9)
 vf.append([export(a)for a in poly])
# Export edge-length squares at the right endpoint.
emap={e:sum((a*K(QQ(1,4))**i for i,a in enumerate(row)),z)for e,row in zip(edges,L)}
# The reflection of boundary arclength s -> 5-s exchanges both poles.
# A,D,F are the centers (D of pair 6,8; F=7) of an actual planar
# patch, all taken from the plus sheet representatives at t=1/4.
pairs=[(0,5),(1,4),(2,3),(6,8),(9,10)]
qsign=[0,1,1,0,0]
def Bd(j,side):return [x.evaluate(t,K(QQ(1,4))) for x in bd(j,side)]
ad2=lambda v,w:v[0]*w[0]+g*v[1]*w[1]
mv=lambda v,w:[x-y for x,y in zip(v,w)]
pv=lambda v,w:[x+y for x,y in zip(v,w)]
sv=lambda v,a:[x*a for x in v]
V=[sv(mv(Bd(a,d),Bd(b,d)),K(QQ(1,2))) for (a,b),d in zip(pairs,qsign)]
assert all(sg(ad2(v,v))>0 for v in V)
assert all(not (v[0]*V[0][1]-v[1]*V[0][0]) for v in V)
assert sg(ad2(V[3],V[0]))==-1  # The order 0,8,7,6,5 in the plus pentagon.
for j,desire in enumerate([1,1,1,-1,1]):
    if sg(ad2(V[j],V[0]))!=desire:V[j]=sv(V[j],-o)
VX={7:(5,[z,z])}
for j,(a,b) in enumerate(pairs):
    VX[a]=(j,V[j]);VX[b]=(j,sv(V[j],-o))
lens={}
for (a,b),q in emap.items():
    i,v=VX[a];j,w=VX[b];d=mv(v,w);e=q-ad2(d,d)
    if i==j:assert not e
    else:
        ij=tuple(sorted([i,j]))
        assert ij not in lens or lens[ij]==e,(a,b,ij)
        lens[ij]=e
ell=lambda a,b:lens[tuple(sorted([a,b]))]
assert sorted(lens)==[(0,1),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(2,3),(2,5),(3,5)]
A=sv(pv(Bd(0,0),Bd(5,0)),K(QQ(1,2)))
D=sv(pv(Bd(6,0),Bd(8,0)),K(QQ(1,2)))
F0=Bd(7,0)
AD=mv(D,A);AF=mv(F0,A);DF=mv(F0,D);ad=ad2(AD,AD)
r=ad2(AD,AF)/ad
assert sg(r-o)>0 and AF==sv(AD,r)
assert ell(0,3)==ad and ell(0,5)==ad2(AF,AF) and ell(3,5)==ad2(DF,DF)
bN=(ell(0,1)+ad-ell(1,3))/K(2)
cN=(ell(2,3)-ell(2,5)+(r*r-o)*ad)/(K(2)*(r-o))
bY=ell(0,1)-bN*bN/ad
cY=ell(2,3)-(cN-ad)**2/ad
assert sg(bY)==1 and sg(cY)==1
bcY=(bY+cY+(bN-cN)**2/ad-ell(1,2))/K(2)
assert sg(bcY)>0 and bcY**2==bY*cY
ea,eb,ab=ell(0,4),ell(1,4),ell(0,1)
f=(ea+ab-eb)/K(2)
eY=ea-f*f/ab
assert sg(eY)>0
endpoint=list(map(flat,[ad,r,bN,bY,cN,cY,ab,f,eY]+[ad2(v,v) for v in V]))
# Verify the planar no-crossing quotient triangulation and the seam-edge pairings.
phase=lambda j,side:t+((-1)**side)*rr[j]
probe=K(QQ(1,8))
def smod(j,side):
 r=phase(j,side);v=r.evaluate(t,probe)
 k=next(k for k in range(-9,10)if sg(v-K(k))>=0 and sg(v-K(k+1))<0)
 return r-R((k//9)*9)
verts=[(j,d)for j in range(11)for d in range(1 if j>=9 else 2)]
def vnorm(j,k):return (j,k if j<9 else 0)
def ordkey(z0):return smod(*z0).evaluate(t,probe)
verts.sort(key=cmp_to_key(lambda a,b:sg(ordkey(a)-ordkey(b))))
assert len(verts)==20
assert all(sg(ordkey(w)-ordkey(v))==1 for v,w in zip(verts,verts[1:]))
# Boundary order proved algebraically: every affine difference is positive at .25 and nonnegative at 0.
lo,hi=K(0),K(QQ(1,4))
gaps=[smod(*w)-smod(*v)for v,w in zip(verts,verts[1:])]+[9+smod(*verts[0])-smod(*verts[-1])]
assert all(gap.degree(t)<=1 and sg(gap.evaluate(t,lo))>=0 and sg(gap.evaluate(t,hi))>0 for gap in gaps)
ii={v:j for j,v in enumerate(verts)}
bdE={tuple(sorted([j,(j+1)%20]))for j in range(20)}
bdfold={tuple(sorted([verts[a][0],verts[b][0]]))for a,b in bdE}
assert bdfold.issubset(set(edges)) and len(bdfold)==10
def supports(J):
 a,b=map(int,J)
 s0=smod(a,b);u=s0.evaluate(t,probe)
 j=next(k for k in range(9)if sg(u-K(k))>=0 and sg(u-K(k+1))<0)
 if u==K(j):
    assert s0==R(j)
    return {j%9,(j-1)%9}
 assert sg(s0.evaluate(t,lo)-K(j))>=0 and sg(s0.evaluate(t,hi)-K(j))>0
 assert sg(s0.evaluate(t,lo)-K(j+1))<=0 and sg(s0.evaluate(t,hi)-K(j+1))<0
 return {j%9}
# Each boundary interval is matched in reverse cyclic orientation.
foldedDir=Counter((v[0],w[0]) for v,w in zip(verts,verts[1:]+verts[:1]))
assert all(a!=b and k==1 and foldedDir[b,a]==1 for (a,b),k in foldedDir.items())
# The oriented face stream is a consistently oriented triangulated sphere.
faceDir=Counter((x,y) for f in oriented for x,y in zip(f,f[1:]+f[:1]))
assert sorted(tuple(sorted(f))for f in oriented)==faces
assert set(tuple(sorted(e))for e in faceDir)==set(edges)
assert all(a!=b and k==1 and faceDir[b,a]==1 for (a,b),k in faceDir.items())
P0=[list(range(20))]
for i,j in edges:
 a,b=erecs[i,j];edge=tuple(sorted([ii[vnorm(i,a)],ii[vnorm(j,b)]]))
 if edge in bdE:continue
 p,q=edge
 assert not (supports(verts[p])&supports(verts[q]))
 cells=[k for k in P0 if p in k and q in k]
 assert len(cells)==1,(i,j,cells)
 u0=cells[0];r0,s0=sorted([u0.index(p),u0.index(q)])
 assert s0-r0>1 and s0-r0<len(u0)-1
 P0.remove(u0);P0.extend([u0[r0:s0+1],u0[s0:]+u0[:r0+1]])
assert len(P0)==18 and all(len(p)==3 for p in P0)
assert all(not (supports(verts[p[0]])&supports(verts[p[1]])&supports(verts[p[2]]))for p in P0)
assert sorted(tuple(sorted(verts[i][0]for i in p))for p in P0)==faces
# Proof-specific endpoint group membership (and exactly 12 oriented incidences).
groups=[{0,5,6,7,8},{1,2,3,4},{0,5,9,10},{1,4,9,10}]
cop=[a for a in tests if any(set(map(int,a.split(','))).issubset(p) for p in groups)]
assert len(cop)==12
print(json.dumps({'rank':int(rank),'pivot':pivot,'idx':xxi,'edges':edges,'l':[list(map(flat,p))for p in L],'p0':[list(map(flat,p))for p in P],
                  'eq':[[export(v)for v in x]for x in eq],'faces':faces,'g':flat(g),
                  'tests':tests,'vt':vf,'oriented':oriented,'net':[verts,P0],'ept':endpoint,'coplanar':cop}))
