
import sympy as s
t,x=s.symbols('t x')
q=s.sqrt(5)
a=(q-1)/4;b=-(q+1)/4
Q=s.Rational
c=s.expand
cs=(1,a,b,b,a)
def dir_(i,z):
    p=[s.S(0)]*5
    p[i%5]=1-z;p[(i+1)%5]=z;return s.Matrix(p)
p=[dir_(0,t),dir_(0,2*t),dir_(1,0),dir_(1,2*t),dir_(2,0),
   dir_(2,2*t),dir_(2,t+Q(1,2)),dir_(3,0),dir_(3,2*t),dir_(4,0),
   dir_(4,2*t),dir_(0,0)]
G0=s.Matrix([[cs[(i-j)%5] for j in range(5)] for i in range(5)])
def d2(i,j):
    v=p[i]-p[j];return c((v.T*G0*v)[0])
paths={(0,1):(11,10),(0,3):(1,5),(0,4):(1,3),(0,5):(11,0),(0,6):(1,6),
       (1,2):(10,8),(1,4):(10,9),(1,5):(10,0),(2,3):(8,7),(2,4):(8,9),
       (2,5):(8,0),(2,6):(8,6),(3,4):(5,3),(3,6):(7,6),(5,6):(0,6)}
L={key:d2(*v) for key,v in paths.items()}
L[4,5]=c(2*(1-a)*((1+(3*a-2)*t)**2+9*(1-a*a)*t*t))
L[0,2]=x
def det(D,i,j,k,m):
    l=lambda a,b:D[tuple(sorted((a,b)))] if a!=b else s.S(0)
    order=(j,k,m)
    G=s.Matrix([[(l(i,u)+l(i,v)-l(u,v))/2 for v in order]for u in order])
    return c(G.det())
def pol(ring):
    return [det(L,0,2,a,b) for a,b in zip(ring,ring[1:]+ring[:1])]
def upper(P):
    A,B,C=s.Poly(P,x).all_coeffs()
    return c(C-B*B/(4*A)),A,B,C
p3=det(L,1,2,4,5)
big=pol([1,4,3,6,5])
small=pol([4,3,6,5])


from fractions import Fraction as F
from math import isqrt
R=(F(2236067977499,10**12),F(2236067977500,10**12))
assert R[0]**2<5<R[1]**2
def const(z):
    x,y=s.expand(z).coeff(q,0),s.expand(z).coeff(q,1)
    assert x.is_Rational and y.is_Rational
    assert s.expand(z-x-y*q)==0
    def F0(z):return F(int(s.numer(z)),int(s.denom(z)))
    x,y=F0(x),F0(y)
    p=(x+y*R[0],x+y*R[1])
    return min(p),max(p)
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def times(a,b):
    p=[x*y for x in a for y in b]
    return min(p),max(p)
def div(a,b):
    assert b[0]*b[1]>0
    return times(a,(1/b[1],1/b[0]))
def ev(row,X):
    z=(F(0),F(0))
    for a in row:z=plus(times(z,X),a)
    return z
def parts(f):
    return tuple([const(z)for z in s.Poly(P,t).all_coeffs()]
                 for P in s.cancel(f,extension=q).as_numer_denom())
SCALE=10**10
def upper_sqrt(U):
    if U<=0:return F(0)
    return F(isqrt(U.numerator*SCALE*SCALE//U.denominator)+1,SCALE)
def run(row):
    cache=[parts(f)for f in row]
    best=F(0)
    for a in range(2048):
        T=(F(a,4*2048),F(a+1,4*2048))
        hi=sum(upper_sqrt(div(ev(n,T),ev(d,T))[1])for n,d in cache)/6
        assert hi<F(196,1000), (a,hi)
        best=max(best,hi)
    print('circumradius-one upper:',best,float(best))
# For circumradius one: (surface area)^2=(125+25 sqrt(5))/32.
S2=const((125+25*q)/32)
assert F(196,1000)**4<F(54,1000)**4*S2[0]**3
run([upper(f)[0] for f in small]+[p3])
run([upper(f)[0] for f in big])

# The (1,1,3) Y, via its explicitly symmetric triangular bipyramid.

rr=(dir_(0,0),dir_(0,Q(1,2)),dir_(1,0),dir_(1,Q(1,2)),
    dir_(2,0),dir_(3,0),dir_(3,Q(1,2)),dir_(4,0))
folded=(0,1,0,2,0,3,4,3)
net=((1,3),(1,7),(1,6),(3,5),(3,6),(2,1),(2,3),(0,7),(5,6))
Y={}
for a0,b0 in net:
    v=rr[a0]-rr[b0]
    Y[tuple(sorted((folded[a0],folded[b0])))]=c((v.T*G0*v)[0])
assert c(det(Y,1,2,3,0)-(25-5*q)/128)==0
assert c(det(Y,1,2,3,4)-(75+35*q)/256)==0

U=const((25-5*q)/128)
V=const((75+35*q)/256)
W=U[1]+V[1]+2*upper_sqrt(U[1]*V[1])
assert W**2<(36*F(51,1000)**2)**2*S2[0]**3
print("Exact checked: two specified pentagonal nets <.054; the branched pentagon <.051.")
