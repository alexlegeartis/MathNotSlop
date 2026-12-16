"""Exact source net, cyclotomic edge equations, determinants, endpoint for n=11."""
import sympy as s, json, itertools as it
from fractions import Fraction as F
from functools import cmp_to_key

from sympy.polys.domains import QQ
from sympy.polys.rings import ring
N=11; nv=N+2; dim=3*nv-6
u=s.Symbol('u')
K=QQ.algebraic_field(s.CRootOf(32*u**5+16*u**4-32*u**3-12*u**2+6*u+1,4)); C=K.from_sympy(K.ext.as_expr())
def sg(a):
    if not a: return 0
    A=[F(int(q.numerator),int(q.denominator))for q in a.to_list()]
    lo,hi=F(4,5),F(9,10)
    cubic=lambda z:32*z**5+16*z**4-32*z**3-12*z**2+6*z+1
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
xx=[o,C];yy=[z,o]
for j in range(2,N+1):
 xx.append(2*C*xx[-1]-xx[-2]);yy.append(2*C*yy[-1]-yy[-2])
g=o-C*C
# Directed half-boundary pairs, labels 11,12 are the fixed points.
rr=[t]+[R(j)-t for j in range(1,6)]+[R(N-j)+t for j in range(6,N)]+[R(0),R(N)/2]
def bd(j,side):
    r=t+((-1)**side)*rr[j]
    v=r.evaluate(t,K(QQ(1,8)))
    k=next(k for k in range(-N,N+1)if sg(v-K(k))>=0 and sg(v-K(k+1))<0)
    w=r-R(k);k%=N
    return [(R(1)-w)*xx[k]+w*xx[k+1],(R(1)-w)*yy[k]+w*yy[k+1]]
faces=[[0,1,10],[0,1,11],[0,6,10],[0,6,12],[0,11,12],[1,2,3],[1,2,10],[1,3,4],[1,4,5],[1,5,11],[2,3,9],[2,9,10],[3,4,8],[3,8,9],[4,5,7],[4,7,8],[5,6,7],[5,6,12],[5,11,12],[6,7,8],[6,8,9],[6,9,10]]
faces=list(map(tuple,faces))
erecs={ (i,j):(a,b) for i,j,a,b in [[0,1,0,0],[0,6,0,0],[0,10,0,0],[0,11,0,0],[0,12,0,0],[1,2,1,1],[1,3,1,1],[1,4,1,1],[1,5,1,1],[1,10,0,0],[1,11,1,0],[2,3,1,1],[2,9,0,0],[2,10,0,0],[3,4,1,1],[3,8,0,0],[3,9,0,0],[4,5,1,1],[4,7,0,0],[4,8,0,0],[5,6,0,0],[5,7,0,0],[5,11,1,0],[5,12,1,0],[6,7,0,0],[6,8,0,0],[6,9,0,0],[6,10,0,0],[6,12,0,0],[7,8,0,0],[8,9,0,0],[9,10,0,0],[11,12,0,0]] }
edges=sorted(erecs)
assert set(edges)==set(it.chain.from_iterable(it.combinations(y,2)for y in faces))
P=[]
for j in range(N):
 i=min(j,N-j)
 P.append([o-xx[i],yy[i],z])
P+=[[z,z,z],[o-xx[5],z,z]]
for j,p in enumerate(P): assert len(p)==3
idx={};xxi=[]
for j in range(nv):
 for a in range(3):
  if (j<N and (j!=2 or a<2)) or (j==N+1 and a==0):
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
 row=[z]*dim
 for k in range(3):
    v=2*[o,g,g][k]*(P[i][k]-P[j][k])
    if (i,k)in idx:row[idx[i,k]]+=v
    if (j,k)in idx:row[idx[j,k]]-=v
 A.append(row)

# Select exactly the independent rows by elimination in the cyclotomic field.
tmp=[row[:] for row in A]
idxe=list(range(dim))
rank=0
for k in range(dim):
 ii=next((i for i in range(rank,dim) if tmp[i][k]),None)
 if ii is None: continue
 tmp[rank],tmp[ii]=tmp[ii],tmp[rank];idxe[rank],idxe[ii]=idxe[ii],idxe[rank]
 v=tmp[rank][k]
 for i in range(rank+1,dim):
  q=tmp[i][k]/v
  if q:tmp[i]=[a-q*b for a,b in zip(tmp[i],tmp[rank])]
 rank+=1
assert rank==2*nv-3, ('rank',rank)
pivot=idxe[:rank]
other=idxe[rank:]
basis=[A[j][:]for j in pivot]
coef=[[o if i==j else z for j in range(rank)]for i in range(rank)]
jj=[]
for k in range(dim):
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
  v=[z]*dim;v[i]=o
  for j,b in zip(pivot,a):v[j]=b
  assert all(not sum((v[e]*A[e][j]for e in range(dim)),z)for j in range(dim))
  assert not sum((v[e]*L[e][1]for e in range(dim)),z)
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
QQs=list(map(quad,range(dim)))
eq=[]
for e in pivot:eq.append(({():-L[e][1],**{(i,):v for i,v in enumerate(A[e])if v}},QQs[e]))
for row in CC:
 Cj={}
 for e,c in enumerate(row):
   if c:add_eq(Cj,mul_eq(QQs[e],c))
 eq.append((Cj,{}))
def flat(p):
 c=[str(s.Rational(x.numerator,x.denominator))for x in p.to_list()[::-1]]
 return c+['0']*(5-len(c))
def export(q):return [[list(k),flat(v)]for k,v in sorted(q.items())if v]

oriented=[[0,10,1],[0,1,11],[0,6,10],[0,12,6],[0,11,12],[1,2,3],[1,10,2],[1,3,4],[1,4,5],[1,5,11],[2,9,3],[2,10,9],[3,8,4],[3,9,8],[4,7,5],[4,8,7],[5,7,6],[5,6,12],[5,12,11],[6,7,8],[6,8,9],[6,9,10]]
assert sorted(tuple(sorted(abc)) for abc in oriented)==faces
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
 for j in range(nv):
    if j in abc:continue
    name=','.join(map(str,abc+[j]))
    poly=poly3(abc[1:]+[j],abc[0])
    while len(poly)>1 and not poly[0]:poly.pop(0)
    assert poly[0]
    tests[name]=[export(a)for a in poly]
vf=[]
for abc in oriented:
 if N in abc:continue
 poly=poly3(abc,N)
 vf.append([export(a)for a in poly])

# Exact endpoint, built as two parallel chains of circumcircle side midpoints.
# X coordinate is scaled by sqrt(g); Y is literal Euclidean coordinate.
am=-xx[5]
cs=[o,am]; vs=[z,o/(2*am)]
for i in range(2,7):
 cs.append(2*am*cs[-1]-cs[-2]); vs.append(2*am*vs[-1]-vs[-2])
ks=[-5,-4,-2,0,2,4,5,3,1,-1,-3]
XP=(3*vs[6]+vs[4])/4
XP0=[am*vs[abs(i)]*(1 if i>=0 else -1) for i in ks]+[-XP,XP]
YP0=[am*cs[abs(i)] for i in ks]
layer=[int(1<=j<=5) for j in range(N)]
emap={e:sum((a*K(QQ(1,4))**i for i,a in enumerate(row)),z)for e,row in zip(edges,L)}
def horizontal(i,j): return g*(XP0[i]-XP0[j])**2
gap2=emap[0,1]-horizontal(0,1)-(YP0[0]-YP0[1])**2
assert sg(gap2)>0
rs2=[emap[0,11]-horizontal(0,11),emap[1,11]-horizontal(1,11)]
for (i,j),ell in emap.items():
 if j<N:
  assert ell==horizontal(i,j)+(YP0[i]-YP0[j])**2+gap2*(layer[i]!=layer[j]), (i,j,'layer')
 elif i<N:
  assert i in [0,1,5,6]
  assert ell==horizontal(i,j)+rs2[layer[i]],(i,j,'pole')
 else:
  assert (i,j)==(N,N+1) and ell==horizontal(i,j)
big=[{1,2,3,4,5},{0,6,7,8,9,10},{0,6,N,N+1},{1,5,N,N+1}]
endpointzero=[]
for k in tests:
 v=set(map(int,k.split(',')))
 if any(v<=p for p in big): endpointzero.append(k)
assert len(endpointzero)==22
ep=dict(X=list(map(flat,XP0)),Y=list(map(flat,YP0)),layer=layer, gap=flat(gap2),radii=list(map(flat,rs2)),zero=endpointzero)

# Verify the planar no-crossing quotient triangulation and the seam-edge pairings.
phase=lambda j,side:t+((-1)**side)*rr[j]
probe=K(QQ(1,8))
def smod(j,side):
 r=phase(j,side);v=r.evaluate(t,probe)
 k=next(k for k in range(-N,N+1)if sg(v-K(k))>=0 and sg(v-K(k+1))<0)
 return r-R((k//N)*N)
verts=[(j,d)for j in range(nv)for d in range(1 if j>=N else 2)]
def vnorm(j,k):return (j,k if j<N else 0)
def ordkey(z0):return smod(*z0).evaluate(t,probe)
verts.sort(key=cmp_to_key(lambda a,b:sg(ordkey(a)-ordkey(b))))
assert len(verts)==2*N+2
assert all(sg(ordkey(w)-ordkey(v))==1 for v,w in zip(verts,verts[1:]))
# Boundary order proved algebraically: every affine difference is positive at .25 and nonnegative at 0.
lo,hi=K(0),K(QQ(1,4))
gaps=[smod(*w)-smod(*v)for v,w in zip(verts,verts[1:])]+[N+smod(*verts[0])-smod(*verts[-1])]
assert all(gap.degree(t)<=1 and sg(gap.evaluate(t,lo))>=0 and sg(gap.evaluate(t,hi))>0 for gap in gaps)
ii={v:j for j,v in enumerate(verts)}
bdE={tuple(sorted([j,(j+1)%len(verts)]))for j in range(len(verts))}
bdfold={tuple(sorted([verts[a][0],verts[b][0]]))for a,b in bdE}
assert bdfold.issubset(set(edges)) and len(bdfold)==N+1
def supports(J):
 a,b=map(int,J)
 s0=smod(a,b);u=s0.evaluate(t,probe)
 j=next(k for k in range(N)if sg(u-K(k))>=0 and sg(u-K(k+1))<0)
 if u==K(j):
    assert s0==R(j)
    return {j%N,(j-1)%N}
 assert sg(s0.evaluate(t,lo)-K(j))>=0 and sg(s0.evaluate(t,hi)-K(j))>0
 assert sg(s0.evaluate(t,lo)-K(j+1))<=0 and sg(s0.evaluate(t,hi)-K(j+1))<0
 return {j%N}
P0=[list(range(len(verts)))]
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
assert len(P0)==2*N and all(len(p)==3 for p in P0)
assert all(not (supports(verts[p[0]])&supports(verts[p[1]])&supports(verts[p[2]]))for p in P0)
assert sorted(tuple(sorted(verts[i][0]for i in p))for p in P0)==faces
print(json.dumps({'rank':int(rank),'pivot':pivot,'idx':xxi,'edges':edges,'l':[list(map(flat,p))for p in L],'p0':[list(map(flat,p))for p in P],
                  'eq':[[export(v)for v in x]for x in eq],'faces':faces,'g':flat(g),'rec':list(erecs.items()),
                  'tests':tests,'vt':vf,'oriented':oriented,'net':[verts,P0], 'ep':ep}))
