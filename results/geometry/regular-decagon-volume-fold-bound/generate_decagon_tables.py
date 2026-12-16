#!/usr/bin/env python3
# Exact source triangulation and normalized metric equations for n=10.

import sympy as s, math, json,itertools as it
from fractions import Fraction as F
from functools import cmp_to_key

from sympy.polys.domains import QQ
from sympy.polys.rings import ring
import sys
m=int(sys.argv[1]);assert m in [0,1]
u=s.Symbol('u')
K=QQ.algebraic_field(s.CRootOf(16*u**4-20*u**2+5,3)); C=K.from_sympy(K.ext.as_expr())
def sg(a):
    if not a: return 0
    A=[F(int(q.numerator),int(q.denominator))for q in a.to_list()]
    lo,hi=F(94,100),F(99,100)
    quartic=lambda z:16*z**4-20*z**2+5
    assert quartic(lo)<0<quartic(hi)
    while True:
        v,w=0,0
        for q in A:
            x=[v*lo,v*hi,w*lo,w*hi]
            v,w=min(x)+q,max(x)+q
        if v>0:return 1
        if w<0:return -1
        p=(lo+hi)/2
        if quartic(p)>0:hi=p
        else:lo=p
R,t=ring('t',K)
z=K.zero;o=K.one
kk=lambda k:K(k)
xx=[o,C];yy=[z,o]
for j in range(2,21):
 xx.append(2*C*xx[-1]-xx[-2]);yy.append(2*C*yy[-1]-yy[-2])
g=o-C*C
# Directed half-boundary pairs, labels 10 and 11 are the fixed points.

rr=[t]+[R(j)-t for j in range(1,6)]+[R(10-j)+t for j in range(6,10)]+[R(0),R(5)]
def bd(j,side):
    r=t+((-1)**side)*rr[j]
    v=r.evaluate(t,K(QQ(1,8)))
    k=next(k for k in range(-10,11)if sg(v-K(k))>=0 and sg(v-K(k+1))<0)
    w=r-R(k);k%=10
    return [(R(1)-w)*xx[2*k]+w*xx[2*k+2],(R(1)-w)*yy[2*k]+w*yy[2*k+2]]
nets=json.loads('[{"face":[[0,1,9],[0,1,10],[0,6,9],[0,6,11],[0,10,11],[1,2,3],[1,2,9],[1,3,4],[1,4,5],[1,5,10],[2,3,8],[2,8,9],[3,4,7],[3,7,8],[4,5,6],[4,6,7],[5,6,11],[5,10,11],[6,7,8],[6,8,9]],"rec":{"0,1":[0,0],"0,6":[0,0],"0,9":[0,0],"0,10":[0,0],"0,11":[0,0],"1,2":[1,1],"1,3":[1,1],"1,4":[1,1],"1,5":[1,1],"1,9":[0,0],"1,10":[1,0],"2,3":[1,1],"2,8":[0,0],"2,9":[0,0],"3,4":[1,1],"3,7":[0,0],"3,8":[0,0],"4,5":[1,1],"4,6":[0,0],"4,7":[0,0],"5,6":[0,0],"5,10":[1,0],"5,11":[0,0],"6,7":[0,0],"6,8":[0,0],"6,9":[0,0],"6,11":[0,0],"7,8":[0,0],"8,9":[0,0],"10,11":[0,0]},"oriented":[[0,1,9],[0,10,1],[0,9,6],[0,6,11],[0,11,10],[1,3,2],[1,2,9],[1,4,3],[1,5,4],[1,10,5],[2,3,8],[2,8,9],[3,4,7],[3,7,8],[4,5,6],[4,6,7],[5,11,6],[5,10,11],[6,8,7],[6,9,8]]},{"face":[[0,1,9],[0,1,10],[0,6,7],[0,6,11],[0,7,8],[0,8,9],[0,10,11],[1,2,5],[1,2,9],[1,5,10],[2,3,5],[2,3,8],[2,8,9],[3,4,5],[3,4,7],[3,7,8],[4,5,6],[4,6,7],[5,6,11],[5,10,11]],"rec":{"0,1":[0,0],"0,6":[0,0],"0,7":[0,0],"0,8":[0,0],"0,9":[0,0],"0,10":[0,0],"0,11":[0,0],"1,2":[1,1],"1,5":[1,1],"1,9":[0,0],"1,10":[1,0],"2,3":[1,1],"2,5":[1,1],"2,8":[0,0],"2,9":[0,0],"3,4":[1,1],"3,5":[1,1],"3,7":[0,0],"3,8":[0,0],"4,5":[1,1],"4,6":[0,0],"4,7":[0,0],"5,6":[0,0],"5,10":[1,0],"5,11":[0,0],"6,7":[0,0],"6,11":[0,0],"7,8":[0,0],"8,9":[0,0],"10,11":[0,0]},"oriented":[[0,1,9],[0,10,1],[0,7,6],[0,6,11],[0,8,7],[0,9,8],[0,11,10],[1,5,2],[1,2,9],[1,10,5],[2,5,3],[2,3,8],[2,8,9],[3,5,4],[3,4,7],[3,7,8],[4,5,6],[4,6,7],[5,11,6],[5,10,11]]}]')
faces=[tuple(e)for e in nets[m]['face']]
erecs=nets[m]['rec']
edges=sorted(tuple(map(int,e.split(',')))for e in erecs)
assert set(edges)==set(it.chain.from_iterable(it.combinations(y,2)for y in faces))
P=[]
for j in range(10):
 i=2*min(j,10-j) if m==0 else min(abs(2*j-1),20-abs(2*j-1))
 P.append([(o if m==0 else C)-xx[i],yy[i],z])
P+=[[z,z,z],[2*(o if m==0 else C),z,z]]
for j,p in enumerate(P): assert len(p)==3
idx={};xxi=[]
for j in range(12):
 for a in range(3):
  if (j<10 and j!=2) or (j==2 and a<2) or (j==11 and a==0):
    idx[j,a]=len(xxi);xxi.append((j,a))
N=30
assert len(xxi)==N and len(edges)==N
L=[]
A=[]
for i,j in edges:
 a,b=erecs[f'{i},{j}']
 f=bd(i,a);h=bd(j,b)
 d=(f[0]-h[0])**2+g*(f[1]-h[1])**2
 assert d.degree(t)<=2
 if m==1:
   d=sum((R(d.get((k,),z))*(R(1)/2-t)**k for k in range(3)),R(0))
 ll=[d.get((k,),z)for k in range(3)]
 assert ll[0]==(P[i][0]-P[j][0])**2+g*(P[i][1]-P[j][1])**2
 L.append(ll)
 row=[z]*N
 for k in range(3):
    v=2*[o,g,g][k]*(P[i][k]-P[j][k])
    if (i,k)in idx:row[idx[i,k]]+=v
    if (j,k)in idx:row[idx[j,k]]-=v
 A.append(row)


rank=21
lines, cols, pivot = [a[:] for a in A],[],list(range(N))
for j in range(N):
    r=len(cols)
    ii=next((i for i in range(r,N)if lines[i][j]),None)
    if ii is None:continue
    lines[r],lines[ii]=lines[ii],lines[r];pivot[r],pivot[ii]=pivot[ii],pivot[r]
    q=lines[r][j];lines[r]=[x/q for x in lines[r]]
    for i in range(r+1,N):
        q=lines[i][j]
        if q:lines[i]=[x-q*y for x,y in zip(lines[i],lines[r])]
    cols.append(j)
assert len(cols)==rank
pivot=pivot[:rank];other=[i for i in range(N)if i not in pivot]
basis=[A[j][:]for j in pivot]
coef=[[o if i==j else z for j in range(rank)]for i in range(rank)]
jj=[]
for k in range(N):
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
  v=[z]*N;v[i]=o
  for j,b in zip(pivot,a):v[j]=b
  assert all(not sum((v[e]*A[e][j]for e in range(N)),z)for j in range(N))
  assert not sum((v[e]*L[e][1]for e in range(N)),z)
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
QQs=list(map(quad,range(N)))
eq=[]
for e in pivot:eq.append(({():-L[e][1],**{(i,):v for i,v in enumerate(A[e])if v}},QQs[e]))
for row in CC:
 Cj={}
 for e,c in enumerate(row):
   if c:add_eq(Cj,mul_eq(QQs[e],c))
 eq.append((Cj,{}))
def flat(p):
 c=[str(s.Rational(x.numerator,x.denominator))for x in p.to_list()[::-1]]
 return c+['0']*(4-len(c))
def export(q):return [[list(k),flat(v)]for k,v in sorted(q.items())if v]

oriented=nets[m]['oriented']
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
sg_oriented = {}
for abc in oriented:
 for i in range(3):
    a,b=abc[i],abc[(i+1)%3]
    sg_edge=1 if a<b else -1
    sg_oriented.setdefault(tuple(sorted((a,b))),[]).append(sg_edge)
assert all(sorted(a)==[-1,1] for a in sg_oriented.values())
move=lambda j:(j+5)%10 if j<10 else 21-j
assert sorted(tuple(sorted(map(move,f)))for f in faces)==faces
cyc = [(0,9,8,7,6),(1,5,4,3,2)]
for P0cyc in cyc:
   cap=[f for f in oriented if all(j in P0cyc for j in f)]
   assert len(cap)==3
   acc={}
   for f in cap:
      for i,j in zip(f,f[1:]+f[:1]):acc[i,j]=1
   assert {p for p in acc if p[::-1] not in acc}==set(zip(P0cyc,P0cyc[1:]+P0cyc[:1]))
extract_ext=lambda fs:{tuple(f)for f in fs if not any(all(j in G for j in f)for G in cyc)}
ext=extract_ext(oriented)
assert len(ext)==14 and ext==extract_ext(nets[1-m]['oriented'])
assert all(any(i in f and j not in f for f in ext)for i in range(12)for j in range(12)if i!=j)
tests={}
for abc in oriented:
 for j in range(12):
    if j in abc:continue
    name=','.join(map(str,abc+[j]))
    poly=poly3(abc[1:]+[j],abc[0])
    while len(poly)>1 and not poly[0]:poly.pop(0)
    assert poly[0]
    tests[name]=[export(a)for a in poly]
vf=[]
for abc in oriented:
 if 10 in abc:continue
 poly=poly3(abc,10)
 vf.append([export(a)for a in poly])
# Verify the planar no-crossing quotient triangulation and the seam-edge pairings.
phase=lambda j,side:t+((-1)**side)*rr[j]
probe=K(QQ(1,8))
def smod(j,side):
 r=phase(j,side);v=r.evaluate(t,probe)
 k=next(k for k in range(-10,11)if sg(v-K(k))>=0 and sg(v-K(k+1))<0)
 return r-R((k//10)*10)
verts=[(j,d)for j in range(12)for d in range(1 if j>=10 else 2)]
def vnorm(j,k):return (j,k if j<10 else 0)
def ordkey(z0):return smod(*z0).evaluate(t,probe)
verts.sort(key=cmp_to_key(lambda a,b:sg(ordkey(a)-ordkey(b))))
assert len(verts)==22
assert all(sg(ordkey(w)-ordkey(v))==1 for v,w in zip(verts,verts[1:]))
# Boundary order proved algebraically: every affine difference is positive at .25 and nonnegative at 0.
lo,hi=K(0),K(QQ(1,2))
gaps=[smod(*w)-smod(*v)for v,w in zip(verts,verts[1:])]+[10+smod(*verts[0])-smod(*verts[-1])]
assert all(gap.degree(t)<=1 and sg(gap.evaluate(t,lo))>=0 and sg(gap.evaluate(t,hi))>=0 and sg(gap.evaluate(t,probe))>0 for gap in gaps)
ii={v:j for j,v in enumerate(verts)}
bdE={tuple(sorted([j,(j+1)%22]))for j in range(22)}
bdfold={tuple(sorted([verts[a][0],verts[b][0]]))for a,b in bdE}
assert bdfold.issubset(set(edges)) and len(bdfold)==11
def supports(J):
 a,b=map(int,J)
 s0=smod(a,b);u=s0.evaluate(t,probe)
 j=next(k for k in range(10)if sg(u-K(k))>=0 and sg(u-K(k+1))<0)
 if u==K(j):
    assert s0==R(j)
    return {j%10,(j-1)%10}
 assert sg(s0.evaluate(t,lo)-K(j))>=0 and sg(s0.evaluate(t,hi)-K(j))>=0
 assert sg(s0.evaluate(t,lo)-K(j+1))<=0 and sg(s0.evaluate(t,hi)-K(j+1))<=0
 return {j%10}
# Reflection of arclength t+r to t-r pairs boundary segments with equal lengths.
assert all(sum(tuple(sorted([verts[a][0],verts[b][0]]))==q for a,b in bdE)==2 for q in bdfold)
P0=[list(range(22))]
for i,j in edges:
 a,b=erecs[f'{i},{j}'];edge=tuple(sorted([ii[vnorm(i,a)],ii[vnorm(j,b)]]))
 if edge in bdE:continue
 p,q=edge
 assert not (supports(verts[p])&supports(verts[q]))
 cells=[k for k in P0 if p in k and q in k]
 assert len(cells)==1,(i,j,cells)
 u0=cells[0];r0,s0=sorted([u0.index(p),u0.index(q)])
 assert s0-r0>1 and s0-r0<len(u0)-1
 P0.remove(u0);P0.extend([u0[r0:s0+1],u0[s0:]+u0[:r0+1]])
assert len(P0)==20 and all(len(p)==3 for p in P0)
assert all(not (supports(verts[p[0]])&supports(verts[p[1]])&supports(verts[p[2]]))for p in P0)
assert sorted(tuple(sorted(verts[i][0]for i in p))for p in P0)==faces
print(json.dumps({'rank':int(rank),'pivot':pivot,'idx':xxi,'edges':edges,'l':[list(map(flat,p))for p in L],'p0':[list(map(flat,p))for p in P],
                  'eq':[[export(v)for v in x]for x in eq],'faces':faces,'g':flat(g),'rec':erecs,
                  'tests':tests,'vt':vf,'change':[[flat(o if i==e else z)for i in range(N)]for e in pivot]+[[flat(v)for v in row]for row in CC],'oriented':oriented,'net':[verts,P0] }))
