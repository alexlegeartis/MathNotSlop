
from fractions import Fraction as F
from math import comb, factorial
N=26
Q=lambda a: [F(z) for z in a]+[F(0)]*(N-len(a))
def mm(a,b):return [sum((a[i]*b[k-i] for i in range(k+1)),F(0)) for k in range(N)]
def ss(a,b):return [x+y for x,y in zip(a,b)]
def sm(a,k):return [x*k for x in a]
def powr(a,e):
 assert a[0]==1
 r=Q([1]); b=Q([1]); c=F(1);d=a[:];d[0]-=1
 for j in range(1,N):
  b=mm(b,d);c*=F(e-j+1,j);r=ss(r,sm(b,c))
 return r
def sh(a,c):
 return [sum((a[j]*comb(j,k)*c**(j-k) for j in range(k,len(a))),F(0)) for k in range(N)]
def div(a,b):
 assert b[0]
 v=Q([])
 for k in range(N):v[k]=(a[k]-sum(b[j]*v[k-j] for j in range(1,k+1)))/b[0]
 return v
Fx=[1,6,5,22,22,8,1]
P0=[-9,-24,-95,-104,-46,-10,-1]
P1=[-9,3,6,1]
ym=powr(Q(Fx),F(1,2))
I0=sum(sm(powr(Q(Fx),F(-1,2)),1)[j]*F((-3)**(j+1),j+1) for j in range(N-2))
I1=sum(sm(powr(Q(Fx),F(-1,2)),1)[j]*F((-3)**(j+2),j+2) for j in range(N-2))
K=I1/I0
def val(v):
 if v==0:return 99
 a,b=v.numerator,v.denominator;r=0
 while a%3==0:a//=3;r+=1
 while b%3==0:b//=3;r-=1
 return r
def res(v,n):
 h=val(v)
 if h<0:return '3^'+str(h)+'*'+str(res(v*F(3)**(-h),n-h))
 assert v.denominator%3!=0
 return (v.numerator*pow(v.denominator,-1,3**n))%(3**n)
print('kappa',val(K),res(K,10))
Co=[]
for j in range(3):
 if j<2:
  v=[0,-3][j]
  yy=sm(powr(sh(Q(Fx),v),F(1,2)),(-1)**j)
  num=ss(sh(Q(P0),v),mm(sh(Q(P1),v),yy))
  a=sm(div(num,sh(Q([9,6,1]) if j==0 else Q([0,0,1]),v)),F(-1,2))
  g=div(Q([v-K,1]), yy)
 else:
  yy=sm(powr(Q(Fx[::-1]),F(1,2)),-1)
  num=ss(Q(P0[::-1]),mm(Q(P1[::-1]),yy))
  a=sm(div(num,Q([1,6,9])),F(-1,2))
  g=div(Q([-1,K]),yy)
 assert a[0]==1
 Co.append([F(0)]+[mm(g,powr(a,F(k,2)))[k-1]/k for k in range(1,13)])
 print('a',j,[val(v) for v in a[:13]],[res(v,6) for v in a[:7]])
 print('g',j,[val(v) for v in g[:8]],[res(v,6) for v in g[:7]])
 print('coe',j,[(k,val(z),res(z,6)) for k,z in enumerate(Co[-1]) if k])
for eps in [1,-1]:
 print('cross',eps,[(k,val(Co[0][k]+eps**k*Co[1][k]),res(Co[0][k]+eps**k*Co[1][k],6)) for k in range(1,13)])
yy=powr(Q(Fx[::-1]),F(1,2))
num=ss(Q(P0[::-1]),mm(Q(P1[::-1]),yy))
assert num[0]==num[1]==0
cinf=sm(div(num[2:]+[F(0),F(0)],Q([1,6,9])),F(1,8))
print('cinfplus',[(k,val(z),res(z,6)) for k,z in enumerate(cinf[:13])])
g=div(Q([-1,K]),yy)
gplus = g[:]
print('gplus',[(k,val(z),res(z,6)) for k,z in enumerate(gplus[:13])])

# Residual zero-class branch q=9*r, solve F(9r)/(27*9r)=0.
cs=[(Co[0][i]-((-1)**(i+1))*Co[1][i])*F(9**(i-1),27) for i in range(1,13)]
assert min(map(val,cs))>=0
print('residual r poly mod 3^8', [res(z,8) for z in cs])
rr=0
for k in range(1,8):
 l=[rr+3**(k-1)*a for a in range(3)]
 ll=[r for r in l if sum(res(c,k)*r**i for i,c in enumerate(cs))%3**k==0]
 assert len(ll)==1
 rr=ll[0]
 print('r mod',3**k,rr)
U=[]
for j in range(2):
 v=[0,-3][j]
 yy=sm(powr(sh(Q(Fx),v),F(1,2)),(-1)**j)
 num=ss(sh(Q(P0),v),mm(sh(Q(P1),v),yy))
 a=sm(div(num,sh(Q([9,6,1]) if j==0 else Q([0,0,1]),v)),F(-1,2))
 g=div(Q([1]), yy)
 U.append([F(0)]+[mm(g,powr(a,F(k,2)))[k-1]/k for k in range(1,13)])
x=rr*9
rN=-9+9*sum((U[0][k]+(-1)**k*U[1][k])*x**k for k in range(1,13))/I0
print('index', [(3**k,res(rN,k)) for k in range(1,9)])

# Rounded certificates used in the proof. The omitted terms in I0 and I1
# start at exponent >=25, with denominator valuation at most v_3(n).
assert val(I0)==1 and res(I0/3,1)==2
assert res(K,4)==12
assert val(Co[0][2])==val(Co[1][2])==0
assert (val(Co[2][2]),val(Co[2][4]),val(Co[2][6]))==(1,0,0)
b=[(Co[0][i]+(-1)**i*Co[1][i]) for i in range(1,4)]
assert res(b[0],4)==54 and res(b[1],2)==6 and res(b[2],1)==1
assert val(Co[0][1]+Co[1][1])==1
assert val(Co[0][2]+Co[1][2])>=1 and val(Co[0][3]+Co[1][3])>=0
assert res(cinf[1]/3,1)==res(cinf[3],1)==2 and val(cinf[2])>=1
assert res(gplus[0],1)==2 and res(gplus[1],1)==1
assert rr%3==2 and res(rN,4)==45
print('3-adic coefficient certificates passed.')
