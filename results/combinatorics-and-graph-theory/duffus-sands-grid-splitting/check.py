from itertools import product
from fractions import Fraction as F
import random
def ant(a,b):
 m=len(a)-1;k=m+sum(a);n=m+sum(b)
 r=[];c=[];x=y=0
 for i in range(m):
  x+=a[i]+1;y+=b[i]+1;r.append(x);c.append(y)
 return k,n,[(k+1-x,y) for x,y in zip(r,c)]
def missed(k,n,A,o):
 return sum(not any((up and x>=r and y>=c) or (not up and x<=r and y<=c) for (r,c),up in zip(A,o)) for x in range(1,k+1) for y in range(1,n+1))
def formula(a,b,o):
 m=len(o);return sum((1+a[i])*(1+b[j+1]) if not o[i] else (1+b[i])*(1+a[j+1]) for i in range(m) for j in range(i,m) if all(o[t]==o[i] for t in range(i,j+1)))-m
a=(6,6,6,0,0,0);b=(0,0,0,6,6,6);k,n,A=ant(a,b)
assert (k,n)==(23,23) and A==[(17,1),(10,2),(3,3),(2,10),(1,17)]
assert min(missed(k,n,A,o) for o in product((0,1),repeat=5))==24
rng=random.Random(12);count=0
for m in range(1,9):
 for _ in range(16):
  col=[rng.randrange(2) for _ in range(m+1)]
  a=[rng.randrange(4) if v==0 else 0 for v in col];b=[rng.randrange(4) if v else 0 for v in col]
  k,n,A=ant(a,b)
  for _ in range(12):
   o=[rng.randrange(2) for _ in range(m)]
   assert formula(a,b,o)==missed(k,n,A,o);count+=1
  # all alternating random phases, independent per same-color block
  block=[0]
  for i in range(1,m+1):block.append(block[-1]+(col[i]!=col[i-1]))
  vals=[]
  for bits in product((0,1),repeat=max(block)+1):
   o=[];last={}
   for i in range(1,m+1):
    if col[i]!=col[i-1]:o.append(int(col[i-1]==0))
    else:
     j=block[i];v=last.get(j,1-bits[j]);o.append(1-v);last[j]=1-v
   vals.append(formula(a,b,o))
  assert F(sum(vals),len(vals))<=k+n-m
def G(o,ns):
 m=len(o)
 return sum(ns)+sum(ns[i] if o[i] else ns[j+1] for i in range(m) for j in range(i,m) if all(o[t]==o[i] for t in range(i,j+1)))
exposed=0
for k in range(1,7):
 O=list(product((0,1),repeat=k));R=2*k+1
 for o in O:
  n=[R**k]
  for t in o:n.append(n[-1]*R if t else n[-1]//R)
  assert min((G(q,n),q) for q in O)==(G(o,n),o) and sum(G(q,n)==G(o,n) for q in O)==1
  exposed+=1
print('k23 exact minimum24; ',count,'rectangle checks; 128 block phase checks;',exposed,'unique exposing checks')
