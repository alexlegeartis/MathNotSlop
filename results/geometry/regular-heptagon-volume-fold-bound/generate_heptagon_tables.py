
import sympy as s, math, json,itertools as it
from fractions import Fraction as F
from functools import cmp_to_key

from sympy.polys.domains import QQ
from sympy.polys.rings import ring
u=s.Symbol('u')
K=QQ.algebraic_field(s.CRootOf(8*u**3+4*u**2-4*u-1,2)); C=K.from_sympy(K.ext.as_expr())
def sg(a):
    if not a: return 0
    A=[F(int(q.numerator),int(q.denominator))for q in a.to_list()]
    lo,hi=F(3,5),F(13,20)
    cubic=lambda z:8*z**3+4*z**2-4*z-1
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
for j in range(2,8):
 xx.append(2*C*xx[-1]-xx[-2]);yy.append(2*C*yy[-1]-yy[-2])
g=o-C*C
# Directed half-boundary pairs, labels 7,8 are the fixed points.
rr=[t]+[R(j)-t for j in range(1,4)]+[R(7-j)+t for j in range(4,7)]+[R(0),R(7)/2]
def bd(j,side):
    r=t+((-1)**side)*rr[j]
    v=r.evaluate(t,K(QQ(1,8)))
    k=next(k for k in range(-7,8)if sg(v-K(k))>=0 and sg(v-K(k+1))<0)
    w=r-R(k);k%=7
    return [(R(1)-w)*xx[k]+w*xx[k+1],(R(1)-w)*yy[k]+w*yy[k+1]]
faces=[(0,1,6),(0,1,7),(0,4,6),(0,4,8),(0,7,8),(1,2,3),(1,2,6),(1,3,7),
       (2,3,5),(2,5,6),(3,4,5),(3,4,8),(3,7,8),(4,5,6)]
erecs={'34':[0,0],'37':[1,0],'46':[0,0],'16':[0,0],'08':[0,0],'25':[0,0],
       '13':[1,1],'45':[0,0],'56':[0,0],'48':[0,0],'01':[0,0],'07':[0,0],
       '04':[0,0],'35':[0,0],'38':[1,0],'06':[0,0],'23':[1,1],'17':[1,0],
       '12':[1,1],'26':[0,0],'78':[0,0]}
edges=sorted((int(e[0]),int(e[1]))for e in erecs)
assert set(edges)==set(it.chain.from_iterable(it.combinations(y,2)for y in faces))
P=[]
for j in range(7):
 i=min(j,7-j)
 P.append([o-xx[i],yy[i],z])
P+=[[z,z,z],[o-xx[3],z,z]]
for j,p in enumerate(P): assert len(p)==3
idx={};xxi=[]
for j in range(9):
 for a in range(3):
  if j in [0,1,2,4,5,6] or (j==3 and a<2) or (j==8 and a==0):
    idx[j,a]=len(xxi);xxi.append((j,a))
L=[]
A=[]
for i,j in edges:
 a,b=erecs[str(i)+str(j)]
 f=bd(i,a);h=bd(j,b)
 d=(f[0]-h[0])**2+g*(f[1]-h[1])**2
 assert d.degree(t)<=2
 ll=[d.get((k,),z)for k in range(3)]
 assert ll[0]==(P[i][0]-P[j][0])**2+g*(P[i][1]-P[j][1])**2
 L.append(ll)
 row=[z]*21
 for k in range(3):
    v=2*[o,g,g][k]*(P[i][k]-P[j][k])
    if (i,k)in idx:row[idx[i,k]]+=v
    if (j,k)in idx:row[idx[j,k]]-=v
 A.append(row)
# These 15 rows have exactly full column rank; reduction below checks it.
pivot=[1,4,6,17,14,11,19,20,0,13,2,9,16,8,18]
rank=15;other=[i for i in range(21)if i not in pivot]
basis=[A[j][:]for j in pivot]
coef=[[o if i==j else z for j in range(rank)]for i in range(rank)]
jj=[]
for k in range(21):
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
  v=[z]*21;v[i]=o
  for j,b in zip(pivot,a):v[j]=b
  assert all(not sum((v[e]*A[e][j]for e in range(21)),z)for j in range(21))
  assert not sum((v[e]*L[e][1]for e in range(21)),z)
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
QQs=list(map(quad,range(21)))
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

oriented=[[0,1,6],[0,7,1],[0,6,4],[0,4,8],[0,8,7],[1,3,2],[1,2,6],[1,7,3],[2,3,5],[2,5,6],[3,4,5],[3,8,4],[3,7,8],[4,6,5]]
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
 for j in range(9):
    if j in abc:continue
    name=''.join(map(str,abc+[j]))
    poly=poly3(abc[1:]+[j],abc[0])
    while len(poly)>1 and not poly[0]:poly.pop(0)
    assert poly[0]
    tests[name]=[export(a)for a in poly]
vf=[]
for abc in oriented:
 if 7 in abc:continue
 poly=poly3(abc,7)
 vf.append([export(a)for a in poly])
# Check exact square roots of the endpoint reflection cross-product consistency.
pairs=[(0,4),(1,3),(5,6),(7,8)]
Z=[1,None,None,None]
emap={e:sum((a*K(QQ(1,4))**i for i,a in enumerate(row)),z)for e,row in zip(edges,L)}
ell2=lambda a,b:emap[tuple(sorted([a,b]))]
Hp=[ell2(a,b)/K(4)for a,b in pairs]
# Compare E2((a,b),(c,d)) terms of each parity. Need exact checks.
def between(u,v):
  S={}
  for i,p in enumerate(pairs[u]):
   for j,q in enumerate(pairs[v]):
    if tuple(sorted([p,q]))not in emap:continue
    c=(-1)**(i+j)
    if c in S:assert S[c]==ell2(p,q)
    S[c]=ell2(p,q)
  if len(S)==2:assert (S[-1]-S[1])**2==16*Hp[u]*Hp[v]
  return {str(i):flat(v)for i,v in S.items()}
ea={str(i)+str(j):between(i,j)for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3)]}
assert ell2(2,1)==ell2(2,3) and ell2(2,5)==ell2(2,6)

# Verify the planar no-crossing quotient triangulation and the seam-edge pairings.
phase=lambda j,side:t+((-1)**side)*rr[j]
probe=K(QQ(1,8))
def smod(j,side):
 r=phase(j,side);v=r.evaluate(t,probe)
 k=next(k for k in range(-7,8)if sg(v-K(k))>=0 and sg(v-K(k+1))<0)
 return r-R((k//7)*7)
verts=[(j,d)for j in range(9)for d in range(1 if j>=7 else 2)]
def vnorm(j,k):return (j,k if j<7 else 0)
def ordkey(z0):return smod(*z0).evaluate(t,probe)
verts.sort(key=cmp_to_key(lambda a,b:sg(ordkey(a)-ordkey(b))))
assert len(verts)==16
assert all(sg(ordkey(w)-ordkey(v))==1 for v,w in zip(verts,verts[1:]))
# Boundary order proved algebraically: every affine difference is positive at .25 and nonnegative at 0.
lo,hi=K(0),K(QQ(1,4))
gaps=[smod(*w)-smod(*v)for v,w in zip(verts,verts[1:])]+[7+smod(*verts[0])-smod(*verts[-1])]
assert all(gap.degree(t)<=1 and sg(gap.evaluate(t,lo))>=0 and sg(gap.evaluate(t,hi))>0 for gap in gaps)
ii={v:j for j,v in enumerate(verts)}
bdE={tuple(sorted([j,(j+1)%16]))for j in range(16)}
bdfold={tuple(sorted([verts[a][0],verts[b][0]]))for a,b in bdE}
assert bdfold.issubset(set(edges)) and len(bdfold)==8
def supports(J):
 a,b=map(int,J)
 s0=smod(a,b);u=s0.evaluate(t,probe)
 j=next(k for k in range(7)if sg(u-K(k))>=0 and sg(u-K(k+1))<0)
 if u==K(j):
    assert s0==R(j)
    return {j%7,(j-1)%7}
 assert sg(s0.evaluate(t,lo)-K(j))>=0 and sg(s0.evaluate(t,hi)-K(j))>0
 assert sg(s0.evaluate(t,lo)-K(j+1))<=0 and sg(s0.evaluate(t,hi)-K(j+1))<0
 return {j%7}
caps=[]
P0=[list(range(16))]
for i,j in edges:
 a,b=erecs[str(i)+str(j)];edge=tuple(sorted([ii[vnorm(i,a)],ii[vnorm(j,b)]]))
 if edge in bdE:continue
 p,q=edge
 assert not (supports(verts[p])&supports(verts[q]))
 cells=[k for k in P0 if p in k and q in k]
 assert len(cells)==1,(i,j,cells)
 u0=cells[0];r0,s0=sorted([u0.index(p),u0.index(q)])
 assert s0-r0>1 and s0-r0<len(u0)-1
 P0.remove(u0);P0.extend([u0[r0:s0+1],u0[s0:]+u0[:r0+1]])
assert len(P0)==14 and all(len(p)==3 for p in P0)
assert all(not (supports(verts[p[0]])&supports(verts[p[1]])&supports(verts[p[2]]))for p in P0)
assert sorted(tuple(sorted(verts[i][0]for i in p))for p in P0)==faces
print(json.dumps({'rank':int(rank),'pivot':pivot,'idx':xxi,'edges':edges,'l':[list(map(flat,p))for p in L],'p0':[list(map(flat,p))for p in P],
                  'eq':[[export(v)for v in x]for x in eq],'faces':faces,'g':flat(g),'rec':erecs,
                  'tests':tests,'vt':vf,'oriented':oriented,'net':[verts,P0],'ept':[ea,list(map(flat,Hp)),[flat(ell2(2,1)),flat(ell2(2,5))]]}))
