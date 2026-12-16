from fractions import Fraction
from math import gcd
from sympy import symbols, Poly, groebner
x,a,b,u,v,i=symbols('x a b u v i')
G=x**3+4*x**2+3*x-1
F=x**6+8*x**5+22*x**4+22*x**3+5*x*x+6*x+1
assert Poly(F-G**2-4*x*(x+3),x).is_zero
P=F-(-G+a*x+b)**2-2*a*(x*x+u*x+v)**2
polys=Poly(P,x).all_coeffs()
gn=groebner(polys+[i*a-1],i,u,v,b,a)
coeffs=[64,896,4320,13168,28372,45364,52977,43192,23384,7840,1296]
assert gn.polys[-1].as_expr()==sum(c*a**(10-j) for j,c in enumerate(coeffs))
candidates=[(p,q) for q in range(1,65) if 64%q==0
            for p in range(-1296,1297) if p and 1296%p==0 and gcd(p,q)==1]
for p,q in candidates:
 assert sum(c*p**(10-j)*q**j for j,c in enumerate(coeffs))!=0
assert F.subs(x,1)!=0 and F.subs(x,-1)!=0
print('Global 2-indivisibility certified:',len(candidates),'rational-root candidates excluded')
