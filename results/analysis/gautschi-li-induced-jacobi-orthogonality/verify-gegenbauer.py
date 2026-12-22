import sympy as S
from sympy.polys.fields import field
from sympy import Poly, gcd, GF
F,a=field('a',S.QQ)
b=a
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
gaps={}
for n in (2,3,4,5):
 m=moments(4*n-3)
 r.append(pol(n,inner(m,pol(n-1,m))))
 b0=r[n-1][-2]-r[n][-2]
 c0=(r[n-1][-3] if n>2 else 0)-b0*r[n-1][-2]-r[n][-3]
 for i in range(n-2):
  gap=(r[n-1][i-1] if i>0 else 0)-b0*r[n-1][i]-c0*r[n-2][i]-r[n][i]
  gaps[n,i]=gap
  print(n,i,S.factor(gap.numer.as_expr()),flush=True)

A=a.as_expr()
k4=Poly(gaps[4,0].numer.as_expr(),A,domain=S.QQ)
k5=Poly(gaps[5,1].numer.as_expr(),A,domain=S.QQ)
d4=Poly((A+1)*(2*A-1)*(2*A-3),A,domain=S.QQ)
d5=Poly((2*A+3)*(2*A-1)*(2*A-3),A,domain=S.QQ)
f=k4.exquo(d4).primitive()[1]
g=k5.exquo(d5).primitive()[1]
assert f.degree()==3 and g.degree()==9
fm=f.set_domain(GF(13))
gm=g.set_domain(GF(13))
assert fm.degree()==3 and gm.degree()==9
assert gcd(fm,gm).degree()==0
print("Gegenbauer certificate PASS")

