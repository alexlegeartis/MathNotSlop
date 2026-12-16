"""Independently verify the analytic bounds, interval counts and exact receipts."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from sys import argv

D=10**20
s=isqrt(3*D*D)
lo,hi=F(s,D),F(s+1,D)
A=2-F(19,6)/lo
s3=F(7,2)/hi-1
def an(y):
    z=(y-1)/(y+1)
    return 2*sum(z**(2*i+1)/(2*i+1) for i in range(20))
l2=an(F(2))
def ll(x):
    i=x.bit_length()-1
    return i*l2+an(F(x,2**i))
assert lo*lo<3<hi*hi and A>0 and s3>0
assert 2-2/hi<F('.846') and 2-F(19,6)/hi<F('.173')
assert F('3.872')**2<15 and (F('3.872')-2)/hi>F('1.08')
assert 3*F('.846')+F('3.09')*F('.173')-2*F('1.08')<1
assert 3*ll(400000)>F('27.4')
assert A*(F(609,100)*ll(1215015)+2*ll(17))>F(125,8)
assert A*(F(609,100)*ll(735018)+2*ll(3))+s3*ll(3)>F(125,8)
assert F(263,2)*A*l2>F(125,8)
assert 122*A*l2+s3*ll(3)>F(125,8)
assert ((1<<75)-1)**200*400000**618>1<<26300

B0=400000; Bcap=(1215014,735017)
Bexp=(1218,609); rexp=(400,200); Cexp=(26300,12200)
assert all(pow(B0,Bexp[c])*pow(543,rexp[c])>1<<Cexp[c] for c in (0,1))

primes=bytearray(b'\1')*(isqrt(Bcap[0])+1)
primes[:2]=b'\0\0'
for p in range(2,isqrt(len(primes)-1)+1):
    if primes[p]:
        for m in range(p*p,len(primes),p):primes[m]=0
squarefree=bytearray(b'\1')*(Bcap[0]+1)
for p in range(3,len(primes),2):
    if primes[p]:
        for m in range(p*p,len(squarefree),p*p):squarefree[m]=0
expected={}
for c in (0,1):
    for r in range(3,542,2):
        if c==0 and r%9 not in (1,8):continue
        q=(1<<Cexp[c])//pow(r,rexp[c])
        if pow(B0,Bexp[c])>q:continue
        a,b=B0,Bcap[c]+1
        while b-a>1:
            m=(a+b)//2
            if pow(m,Bexp[c])<=q:a=m
            else:b=m
        if c==0:
            domain=[x for x in range(B0|1,a+1,2) if x%3]
        elif r%3==0:
            domain=range(B0|1,a+1,2)
        else:
            domain=range(B0+(3-B0)%6,a+1,6)
        expected[c,r]=(a,len(domain),sum(squarefree[x] for x in domain))

def check(path,want):
    lines=Path(path).read_text().splitlines()
    start=lines.pop(0).split(); assert start[:3]==['START',want,'400000']
    assert start[3:] == ['1215014','542','20','3511']
    assert lines.pop()=='DONE'
    rs={}; totals={}; hits=[]
    for l in lines:
        key,*t=l.split(); a=list(map(int,t))
        if key=='ROW':
            c,r,B,raw,sqf,sm,rest,hit=a; assert (c,r) not in rs
            assert (B,raw,sqf)==expected[c,r]
            assert sm>=0 and rest>=0 and hit>=0 and sm+rest+hit==sqf
            rs[c,r]=a[2:]
        elif key=='TOTAL':
            c,*v=a;assert c not in totals
            totals[c]=v
        elif key=='HIT':
            c,b,r,n,l0,l1=a
            assert n==b**3*r*r and n>=3 and n%2==1 and b>=B0 and squarefree[b]
            for j,x in ((-1,l0),(1,l1)):
                u=n+j
                while u%2==0:u//=2
                assert u==x
            hits.append(tuple(a))
        else: raise AssertionError(l)
    assert set(rs)==set(expected)
    calc={c:[sum(v[i] for k,v in rs.items() if k[0]==c) for i in range(1,6)] for c in (0,1)}
    assert totals==calc
    assert [totals[c][-1] for c in (0,1)]==[sum(h[0]==c for h in hits) for c in (0,1)]
    return rs,totals,hits

if __name__=='__main__':
    data=check(argv[1],'fast')
    assert data==check(argv[2],'referee')
    assert not data[-1]
    print('VERIFIED DIRECT TAIL',data[1],len(expected),'rows')
