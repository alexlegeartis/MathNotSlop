from fractions import Fraction as F
from math import isqrt, factorial
def log_unit(t):
    z=(t-1)/(t+1)
    s=sum(2*z**(2*j+1)/(2*j+1) for j in range(40))
    return s,s+2*z**81/(81*(1-z*z))
L2,U2=log_unit(F(2))
def log_interval(t):
    n=0
    while t>=2: t/=2; n+=1
    while t<1: t*=2; n-=1
    a,b=log_unit(t)
    return a+min(n*L2,n*U2),b+max(n*L2,n*U2)
S=10**15
N=10000
H=sum(S//j for j in range(1,N+1))
a,b=log_interval(F(N))
Glo=F(H,S)-b-F(1,2*N)
Ghi=F(H+N,S)-a-F(1,2*N)+F(1,12*N*N)
M=100000
sieve=bytearray(b'\x01')*(M+1)
sieve[:2]=b'\x00\x00'
for p in range(2,isqrt(M)+1):
    if sieve[p]:
        sieve[p*p:M+1:p]=b'\x00'*((M-p*p)//p+1)
P=[p for p in range(2,M+1) if sieve[p]]
J=sum(S//(a*p**a) for p in P for a in range(2,31))
Clo=F(J,S)
Chi=F(J+29*len(P),S)+F(2,31)*(F(1,2**31)+F(1,30*2**30))+F(1,2*M)
Blo,Bhi=Glo-Chi,Ghi-Clo
L10,U10=log_interval(F(10))
Lx=300000*F((L10*S)//1,S)
Ux=300000*F((U10*S)//1+1,S)
Llog,_=log_interval(Lx)
_,Ulog=log_interval(Ux)
small=sum(F(1,p) for p in P if p<=1000)
err=1/Lx**2
lo,hi=Llog+Blo-small-err,Ulog+Bhi-small+err
L,U=F(1150898,100000),F(11508995,1000000)
assert L<lo<hi<U
Q=[p for p in P if 3<=p<=1000]
assert len(Q)==167
D=[F(1)]+[F(0)]*19
for p in Q:
    E=[F(0)]*20
    for j in range(20):
        E[j]=F(p-1,p)*D[j]+(E[j-1]/p if j else 0)
    D=E
T=F(1); E=T
for j in range(1,101):
    T*=U/j; E+=T
E+=(T*U/101)/(1-U/102)
P0=sum(D[j]*L**(k-j)/factorial(k-j) for k in range(10,20) for j in range(k+1))/E
V=2*(2*F(125506,100000)/(1000*F(69,10))-F(168,1000000))
assert P0>F(80044,100000)
assert (P0-V)/2>F(40002,100000)
print(float((P0-V)/2))
