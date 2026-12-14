from itertools import combinations
from math import comb
from random import Random
def C(x,y):return comb(x,y) if 0 <= y <= x else 0
def idx(mask):return [i for i in range(mask.bit_length()) if mask>>i&1]
def row(a,m,r):return [C(m,s)*C(a-m,r-s) for s in range(min(r,m)+1)]
def g(t,m,k,s):return C(s,t)-C(m,t)*(s>=k)
def cmp(A,B,t,m,k):
 assert all(A[l]*B[s]>=A[s]*B[l] for l in range(len(A)) for s in range(l+1,len(A)) if B[l] and B[s])
 D=sum(g(t,m,k,s)*a for s,a in enumerate(A)); E=sum(g(t,m,k,s)*b for s,b in enumerate(B))
 assert D*B[k]>=A[k]*E>=0
 return D
u=0
for r in range(1,46):
 for t in range(1,r+1):
  n=(t+1)*(r-t+1)
  for i in range(r-t+1):
   m=t+2*i;k=t+i
   for a in (n,n+1):
    B=row(a,m,r)
    d=cmp(B,B,t,m,k)
    if a>n and i:assert d>0
    u+=1
  if t<r:
   m=t+2;k=t+1
   assert sum(g(t,m,k,s)*b for s,b in enumerate(row(n-1,m,r)))<0
rng=Random(615462)
f=0
for _ in range(200):
 n=rng.randint(8,13)
 r=rng.randint(2,4)
 t=rng.randint(1,r)
 floor=(t+1)*(r-t+1)
 if floor>n:continue
 mu=rng.randint(floor,n)
 if mu>n:continue
 blocks=[set(rng.sample(range(n),b)) for b in [mu]+[rng.randint(mu,n) for _ in range(6)]]
 blocks=[s for s in blocks if not any(s < v for v in blocks)]
 mu=min(map(len,blocks))
 F=set.union(*(set(combinations(sorted(s),r)) for s in blocks))
 for i in range(r-t+1):
  m=t+2*i;k=t+i
  U=set(rng.sample(range(n),m)); A=[0]*(min(r,m)+1)
  for s in F:A[len(U.intersection(s))]+=1
  d=cmp(A,row(mu,m,r),t,m,k)
  if i and any(A[k:]) and mu>(t+1)*(r-t+1):assert d>0
  f+=1
print('uniform exact cases',u,'arbitrary hereditary cases',f)
