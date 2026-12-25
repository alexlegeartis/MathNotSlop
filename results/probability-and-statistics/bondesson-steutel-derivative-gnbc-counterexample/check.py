"""Exact rational checks of the finite Lagrange coefficient formulas."""
from fractions import Fraction as F
from math import factorial,comb
def mul(x,y,d):
 z=[F(0)]*(d+1)
 for i,a in enumerate(x):
  for j,b in enumerate(y):
   if i+j<=d:z[i+j]+=a*b
 return z
def f_even(p,m):
 d=2*m-1
 A=[F(0)]*(d+1)
 for k in range(1,d+1):
  prod=2
  for j in range(2,k+2):prod*=p-j
  A[k]=F(prod,factorial(k+2))
 power=[F(1)]+[F(0)]*d
 acc=power[:]
 for j in range(1,d+1):
  power=mul(power,A,d)
  coef=(-1)**j*comb(m+j-1,j)
  for k in range(d+1):acc[k]+=coef*power[k]
 B=[F((-1)**k*(k+1)) for k in range(d+1)]
 return -mul(acc,B,d)[d]/(2*m)
N=lambda p:-2*p**5+110*p**4+1279*p**3+3589*p**2+3386*p+964
for p in [F(3,2),F(2),F(7,3),F(5),F(10),F(65),F(66),F(200)]:
 assert f_even(p,1)==(p+4)/6
 assert f_even(p,2)==(p**3+21*p**2+66*p+46)/270
 assert f_even(p,3)==N(p)/34020
assert N(65)==9617454 and N(66)==-33878684
p=F(200)
shifted=1+sum(f_even(p,m)*(2/p)**m for m in range(1,4))
assert shifted==F(-43575259,5000000)
print("24 exact coefficient comparisons passed")
