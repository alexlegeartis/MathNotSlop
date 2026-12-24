from fractions import Fraction as F
def q(a): return F(a,3)+F(1,2)+F(1,6*a) if a else F(0)
def s(a):return F(a+1,2) if a else F(0)
def v(n,a,b):return (q(a)+q(b))/n-((s(a)+s(b))/n)**2
for n in range(2,121):
 m=max(v(n,a,b) for a in range(n) for b in range(n-a))
 b=1 if n<=9 else 3 if n==10 else (2*n-8)//3
 expected=F(1,4) if n==2 else F(2,9) if n==3 else v(n,1,b)
 assert m==expected,(n,b,m,expected)
print("All hinge pairs, n=2,...,120, verified.")
