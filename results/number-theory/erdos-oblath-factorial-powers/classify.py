from bisect import bisect_right
from math import isqrt, factorial
M=1000002
S=bytearray(b'\x01')*M
S[:2]=b'\x00\x00'
for a in range(2,isqrt(M-1)+1):
    if S[a]:
        S[a*a:M:a]=bytes((M-1-a*a)//a+1)
pr=[p for p in range(M) if S[p]]
survivors=[]
mtest=0;ncheck=0
for m in range(2,M):
    a=bisect_right(pr,m//2)
    b=bisect_right(pr,m)
    assert a<b
    p=pr[a]
    nmax=2*p-1
    d=nmax-m
    if d<=0:
        continue
    e=p.bit_length()-1
    if e*(b-a)>(e+2)*d:
        continue
    mtest+=1
    # All primes p in (m/2,m] have valuation one in m!.
    block=1
    for n in range(m+1,nmax+1):
        block*=n
        ncheck+=1
        for sign in (-1,1):
            f=block+sign
            if all(f%p==0 for p in pr[a:b]):
                survivors.append((n,m,sign))
def powers(z):
    out=[]
    for p in range(2,z.bit_length()):
        xlo,xhi=1,1<<((z.bit_length()+p-1)//p)
        while xlo+1<xhi:
            x=(xhi+xlo)//2
            if x**p<=z:xlo=x
            else:xhi=x
        if xlo**p==z and xlo>1:out.append((xlo,p))
    return out
hits=[(n,m,s,x,p) for n,m,s in survivors for x,p in powers(factorial(n)+s*factorial(m))]
assert hits==[(3,2,-1,2,2),(3,2,1,2,3),(5,4,1,12,2)]
print('m<',M,'direct m:',mtest,'direct n:',ncheck,'modular survivors:',survivors,'all solutions:',hits)
