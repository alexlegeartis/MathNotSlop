import sympy as S
from sympy.polys.fields import field
F,a,b=field('a,b',S.QQ)
X,x=field('x',F)
z=a+b
def moments(k):
 m=[F.one]
 for i in range(k):
  m.append(m[-1]*(a+i)/(z+i))
 return m
def pol(n,m):
 M=[[m[i+j] for j in range(n)]+[-m[i+n]] for i in range(n)]
 for k in range(n):
  piv=M[k][k];M[k]=[r/piv for r in M[k]]
  for i in range(n):
   if i!=k:
    d=M[i][k];M[i]=[r-d*s for r,s in zip(M[i],M[k])]
 return [r[-1] for r in M]+[F.one]
def inner(m,q):
 return [sum((q[i]*q[j]*m[k+i+j] for i in range(len(q)) for j in range(len(q))),F.zero) for k in range(len(m)-2*len(q)+2)]
r=[None,[ -a/z,F.one]]
gs={}
for n in (2,3,4):
 m=moments(4*n-3)
 r.append(pol(n,inner(m,pol(n-1,m))))
 b0=r[n-1][-2]-r[n][-2]
 c0=(r[n-1][-3] if n>2 else 0)-b0*r[n-1][-2]-r[n][-3]
 for i in range(n-2):
  gap=(r[n-1][i-1] if i>0 else 0)-b0*r[n-1][i]-c0*r[n-2][i]-r[n][i]
  gs[n,i]=gap
  print(n,i,'ready',flush=True)

d=gs[3,0]/(a-b)
p=gs[4,1]/(a-b)
q=gs[4,0]+gs[4,1]/2
u,v=S.symbols('u v')
def sp(f):
 A,B=S.symbols('a b')
 h,t,m=S.symmetrize(f.numer.as_expr(),[A,B],formal=True)
 if t: raise ValueError(t)
 h=h.subs({m[0][0]:u,m[1][0]:v})
 print('sym',S.Poly(h,u,v).total_degree(),flush=True)
 return h
P,Q,R=map(sp,[d,p,q])

X=S.resultant(P,Q,v);Y=S.resultant(P,R,v)
print('resultant degrees',S.degree(X,u),S.degree(Y,u),flush=True)
fiber2=S.Poly(S.gcd(S.gcd(P.subs(u,2),Q.subs(u,2)),R.subs(u,2)),v).monic()
assert fiber2==S.Poly(v-S.Rational(3,4),v,domain=S.QQ)
print('fiber2',fiber2,flush=True)
f=3*u**3-40*u**2+39*u-38
assert S.Poly(f,u).count_roots(-S.oo,S.oo)==1
expected=u**4*(u-2)*f**2
for k,e in enumerate([30,40,17,23,18,24,20,8],start=1): expected*=(u+k)**e
assert S.Poly(S.gcd(X,Y),u).monic()==S.Poly(expected,u).monic()
theta=S.CRootOf(f,0)
K=S.QQ.algebraic_field(theta)
def proj(p):
  W=S.Poly(p,v)
  def conv(c):
   cs=S.Poly(S.rem(c,f,u),u).all_coeffs()
   r=K.zero
   for c in cs: r=r*K.unit+K.convert(c)
   return r
  return S.Poly.from_dict({j:conv(c) for j,c in W.terms()},v,domain=K)
J=S.gcd(S.gcd(proj(P),proj(Q)),proj(R))
print('fibercubic',J,flush=True)
print('factors f',S.factor(f),flush=True)

assert J.monic()==proj(454*v+51*u**2+2*u+31).monic()
print('unequal Jacobi certificate PASS',flush=True)

