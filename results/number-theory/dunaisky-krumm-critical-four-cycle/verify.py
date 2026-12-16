from fractions import Fraction as F
from itertools import combinations
from math import gcd
def primes(n):
 return [i for i in range(5,n) if all(i%j for j in range(2,int(i**.5)+1))]
def scan(c):
 A=c+c*c-c**3;B=-c*c;D=c**3-c*c-c+1;E=-(c**3-c*c-c);F0=-c*c
 def sat(p):
  def mod(t):return t.numerator*pow(t.denominator,-1,p)%p
  try:a,b,d,e,f=map(mod,(A,B,D,E,F0))
  except ValueError:return None
  if (d*(d*b*b-e*a*b+f*a*a))%p==0:return None
  inv=[0]+[pow(z,-1,p) for z in range(1,p)]
  def ff(x):
   if x==p:return 0
   v=(d*x*x+e*x+f)%p
   return p if v==0 else (a*x+b)*inv[v]%p
  def dxy(x):
   if x==p:return a*inv[d]%p
   v=(d*x*x+e*x+f)%p;n=(a*x+b)%p
   d1=(2*d*x+e)%p
   if v==0:return d1*inv[n]%p
   return (a*v-n*d1)*inv[v*v%p]%p
  C=set()
  for v in range(p+1):
   O=[v]
   while (y:=ff(O[-1])) not in O: O.append(y)
   cy=tuple(O[O.index(y):]);i=cy.index(min(cy));C.add(cy[i:]+cy[:i])
  res=set(); details=[]
  for cy in sorted(C):
   l=len(cy);a0=1
   for v in cy:a0=(a0*dxy(v))%p
   r=0 if a0==0 else next(i for i in range(1,p) if pow(a0,i,p)==1)
   res.add(l)
   if r: res.add(l*r)
   details.append((cy,a0,r))
  return res,details
 rows=[(p,*res) for p in primes(500) if (res:=sat(p))]
 zg=next((z for k in range(1,4) for z in combinations(rows,k) if max(set.intersection(*(x[1] for x in z)))<=4),None)
 return list(zg) if zg else None

import sympy as S
x,t=S.symbols('x t')
def P(y,a,b,d):
    if y is S.oo:return d*x*x+a*x+b
    return d*y*x*x+(y-1)*(a*x+b)
def challenge(f,p,ans):
    got=[int(w.p)*pow(int(w.q),-1,p)%p for w in S.Poly(f,x).all_coeffs()]
    assert got==ans and got[0] and all(sum(w*pow(n,len(got)-1-i,p) for i,w in enumerate(got))%p for n in range(p))

tests=[
  (S.Rational(2),5,{4},[(-1,5,[2,4,3]),(-S.Rational(2,3),7,[5,1,2]),(S.oo,5,[3,3,1])]),
  (-S.Rational(11,3),5,{4},[(S.Rational(3,14),5,[2,0,1]),(S.Rational(33,112),5,[4,0,3]),
      (S.Rational(11,32),13,[7,1,3]),(S.Rational(33,49),5,[2,0,1])]),
  (S.Rational(3,2),7,{1,2,4},[(x,11,[2,10,7,5]),(-2,11,[7,3,4]),(-3,7,[6,2,2]),(-S.Rational(6,5),7,[1,6,6]),
      (S.Rational(6,5),7,[6,2,2]),(S.oo,7,[5,3,3])])]
for t0,p,T,ls in tests:
    local=scan(F(t0))
    assert len(local)==1 and local[0][:2]==(p,T)
    print(t0,local)
    a,b,d=t0+t0*t0-t0**3,-t0*t0,(t0-1)**2*(t0+1)
    f=lambda x0:S.cancel(((a*x+b)/(d*x*x+a*x+b)).subs(x,x0))
    assert f(0)==1 and f(1)==t0
    B=-t0/(t0*t0-t0-1); A=1/(1-t0); Q=t0/(1-t0*t0)
    assert f(t0)==B and f(B)==0 and f(A)==B and f(Q)==t0
    if t0==tests[1][0]:
        assert all(P(S.oo,a,b,d).subs(x,r)==0 for r in (S.Rational(11,32),S.Rational(33,49)))
    if t0==tests[2][0]:
        p0,q0=S.Integer(2),-S.Rational(3,2)
        assert f(p0)==q0 and f(q0)==p0 and f(-3)==q0 and f(S.Rational(6,5))==p0
    for y,r,c in ls: challenge(P(y,a,b,d),r,c)

a,b,d=t+t*t-t**3,-t*t,(t-1)**2*(t+1)
ff=(a*x+b)/(d*x*x+a*x+b)
pa=(t-1)*x*x+(2-t*t)*x-t
pb=S.cancel((ff.subs(x,ff)-x)/(ff-x)).as_numer_denom()[0]
assert S.Poly(pb,x,domain=S.QQ.frac_field(t)).rem(S.Poly(pa,x,domain=S.QQ.frac_field(t))).is_zero
EA=t**4+2*t**3-5*t*t-2*t+5; EB=t**4-4*t+4
assert S.expand(S.discriminant(d*x*x+a*x+b,x)-t*t*EA)==0
assert S.expand(S.discriminant(pa,x)-EB)==0
for g,exp,dd in [(EA,[9,7],-2**8*61),(EB,[8,9],2**8*37)]:
    assert S.discriminant(g,t)==dd
    v=[2+sum((y*y-g.subs(t,n))%p==0 for n in range(p) for y in range(p)) for p in (5,7)]
    assert v==exp
    print(g, "point counts",v)
print("PASS: all local tests, center lifts and positive-rank certificates.")
