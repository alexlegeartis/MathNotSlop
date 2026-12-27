from fractions import Fraction as Q
from math import comb, factorial
from itertools import product
F = [{}, {4:Q(-1,20)}, {6:Q(1,105),8:Q(1,800)},
     {8:Q(-3,1400),10:Q(-1,2100),12:Q(-1,48000)},
     {10:Q(1,1925),12:Q(269,1764000),14:Q(1,84000),16:Q(1,3840000)}]
def mat(n,r):
    A=[[Q(0) for j in range(n)] for i in range(n)]
    for i,j in product(range(n),repeat=2):
        for l,c in F[r].items():
            if (l+i-j)%2: continue
            a=(l+i-j)//2; b=l-a
            if min(a,b,i-a,j-b)<0: continue
            A[i][j]+=c*comb(l,a)*Q(factorial(j),factorial(j-b))
    return A
def mul(A,B):
    n=len(A)
    return [[sum((A[i][s]*B[s][j] for s in range(n)),Q(0))
             for j in range(n)] for i in range(n)]
def tr(A): return sum((A[i][i] for i in range(len(A))),Q(0))
def trp(A,B):
    return sum((A[i][j]*B[j][i]
                for i,j in product(range(len(A)),repeat=2)),Q(0))
def actual(n):
    a,b,c,d=[mat(n,r) for r in range(1,5)]
    aa=mul(a,a)
    return [tr(a),tr(b)-trp(a,a)/2,tr(c)-trp(a,b)+trp(aa,a)/3,
            tr(d)-trp(a,c)-trp(b,b)/2+trp(aa,b)-trp(aa,aa)/4]
def expected(n):
    v=n*(n-1)*(n-2)
    return [Q(-v,10), Q(-v*(31*n+33),4200),
            Q(v*(5*n*n-50*n+63),3500),
            Q(v*(19874*n**3-133350*n*n+191699*n+1137),16170000)]
for n in range(10):
    a,b=actual(n),expected(n)
    assert all(a[r]==b[r] for r in range(4) if n<=2*(r+1)+1)
