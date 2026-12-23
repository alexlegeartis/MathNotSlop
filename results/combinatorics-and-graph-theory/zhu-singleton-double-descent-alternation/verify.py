from fractions import Fraction as F
from math import isqrt, factorial
from itertools import accumulate, permutations
def atan_interval(q,N):
    s=sum((F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(N)),F(0))
    v=s+F((-1)**N,(2*N+1)*q**(2*N+1))
    return min(s,v),max(s,v)
a,b=atan_interval(5,28); c,d=atan_interval(239,28)
pi0,pi1=16*a-4*d,16*b-4*c
D=10**30; E=10**45; R=isqrt(3*E*E)
r0,r1=2*pi0*E/(3*(R+1)),2*pi1*E/(3*R)
J=r0*D//1
lo,hi=F(J,D),F(J+1,D)
assert lo<=r0<=r1<=hi<F(5,4)
def moment(a,b):
    return (F(1,(a+2)*(b+1))-F(1,(a+1)*(b+1)*(b+2))
            +F(factorial(a+2)*factorial(b),(a+1)*(a+2)*factorial(a+b+3)))
A=[F(1)];B=[F(0)]; N=36; H=47
M=[[moment(a,j+1) for a in range(H+1)] for j in range(N)]
lp=[lo**i for i in range(H+N)]; hp=[hi**i for i in range(H+N)]
err=2*F(5,4)**(H+N)/factorial(N+1)/6
G=[]
for h in range(H+1):
    fl=fu=F(0)
    for j,row in enumerate(M):
        c=F((1,1,0,-1,-1,0)[j%6],factorial(j+1))*sum((x*y for x,y in zip(A,row)),F(0))
        t,u=c*lp[h+j],c*hp[h+j]
        fl+=min(t,u);fu+=max(t,u)
    G.append((fl-err,fu+err))
    assert G[-1][0]>0
    A,B=([F(0)]+[(x+y)/(i+1) for i,(x,y) in enumerate(zip(A,B))],
         [sum((x/(i+1) for i,x in enumerate(A)),F(0))]+[-x/(i+1) for i,x in enumerate(A)])
for h in range(30):
    if h%2==0:L=G[h][0]-G[h+1][1]
    else:L=G[h+1][0]-G[h][1]
    assert L>F(1,2**(h+10))
bound=[]
for h in range(45):
    a,b,c,d=G[h:h+4]
    L=a[0]*d[0]-b[1]*c[1] if h%2==0 else b[0]*c[0]-a[1]*d[1]
    assert L>F(1,2**(h+14)),(h,float(L))
assert 156*F(2,3)**30<F(1,1024)
assert 1400*F(2,3)**45+F(1,2**45)<F(9,16*64*240)
assert F(1000,2**60)<F(1,2**39)
assert F(128,2**70)<F(1,2**58)
def nxt(t):
    a,b=t
    A=list(accumulate([0]+[x+y for x,y in zip(a,b)]))
    B=([0]+list(accumulate(a[::-1])))[::-1]
    return A,B
t=([1],[0]); ts={}; c1=c2=0; fails=[]
for n in range(2,117):
    a,b=t
    ts={i:nxt(s) for i,s in ts.items()}
    if n>=3:
        ts[n-1]=([0]*n,([0]+list(accumulate(b[::-1])))[::-1])
    t=nxt(t)
    w={i:sum(a)+sum(b) for i,(a,b) in ts.items()}
    if n<=91:
        for i in range(2,(n+1)//2):
            assert (-1)**i*(w[i]-w[i+1])>0
            c1+=1
    for i in range(2,(n+1)//2-1):
        if (-1)**i*(w[i]*w[i+3]-w[i+1]*w[i+2])<=0:
            fails.append((n,i,[w[j] for j in range(i,i+4)]))
        c2+=1
assert fails==[(7,2,[426,363,462,363])]
from collections import Counter
def brute(n):
    return Counter(tuple(i+1 for i in range(1,n-1) if p[i-1]>p[i]>p[i+1])
                   for p in permutations(range(n)))
q5,q7=brute(5),brute(7)
assert 0<q5[(3,)]<2*q5[(4,)]
assert [q7[(i,)] for i in range(2,6)]==[426,363,462,363]
print('r bracket lo numerator',J)
print('finite checks',c1,c2,'sole exception',fails)
