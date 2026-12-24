from math import factorial
from fractions import Fraction as Q
M=40
S=10**9
D=300
F=[factorial(j) for j in range(M+1)]
def E(N,d):
    den=sum(N**j*d**(M-j)*(F[M]//F[j]) for j in range(M+1))
    return (S*d**M*F[M]+den-1)//den
vals=[]
for i in range(150,360):
    u2=i+1 if 6*(i+1)<=5*D else i
    G=(2*D-i-1)*S-D*S//1000
    for n in range(2,6):
        u=u2 if n==2 else i
        G-=n**3*(n*n*u-2*D)*E((n*n-1)*u,D)
    vals.append(G)
assert min(vals)==4604205204
assert 6*6**5*E(35,2) < 5*S//4000
assert 200*7**5*E(13,2) < 6**5*S
H=36*sum(n*(n*n-1)**2*E(6*(n*n-1),5) for n in range(2,6))
assert H==18174537432
assert 100*H < 73*25*S
for k,b in [(21,11*10**12),(19,3*10**11),(17,10**10)]:
    assert b*b>2**k*factorial(k)
assert 8*(Q(11*10**12,32)+Q(3*3*10**11,8)+Q(3*10**10,8))/Q(31,5)**16 < 1
print("All exact integer and rational bounds verified.")
