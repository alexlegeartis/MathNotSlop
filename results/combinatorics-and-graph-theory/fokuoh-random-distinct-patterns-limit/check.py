"""Finite diagnostics only: enumerate actual subsequences; verify graph classification identity."""
from collections import defaultdict
from random import Random
from itertools import combinations
from fractions import Fraction as F
R=Random(260113194)
def classes(p):
    d=defaultdict(list)
    for m in range(1<<len(p)):
        I=tuple(i for i in range(len(p)) if m>>i&1)
        pos={p[i]:j for j,i in enumerate(sorted(I,key=lambda a:p[a]))}
        d[tuple(pos[p[i]] for i in I)].append(I)
    return d
def good_pair(p,S,T):
    fixed=set(S)&set(T)  # not necessarily fixed under bijection
    arrows=dict(zip(S,T)); fix={i for i,j in arrows.items() if i==j}
    e=[(i,j) for i,j in arrows.items() if i!=j]
    if len({i for i,j in e}&{j for i,j in e}):return False
    for coord in (list(range(len(p))),p):
        f=sorted(coord[i] for i in fix)
        gaps=[]
        for i,j in e:
            l,r=sorted((coord[i],coord[j]))
            if any(l<x<r for x in f): return False
            gaps.append(sum(x<l for x in f))
        if len(set(gaps))<len(gaps):return False
    return True
def gadgets(p,L):
    gs=[]
    for i,j in combinations(range(len(p)),2):
        a=j-i;b=abs(p[i]-p[j])
        if max(a,b)>L:continue
        lo,hi=sorted((p[i],p[j]))
        mask=sum(1<<k for k in range(len(p)) if i<=k<=j or lo<=p[k]<=hi)
        gs.append((mask,(1<<i)|(1<<j),a+b))
    return gs
def check(p,L):
    d=classes(p);gs=gadgets(p,L)
    disjoint=all((g[0]&h[0])==0 for g,h in combinations(gs,2))
    good=0; allS=0
    # When pairwise disjoint and all collisions have only isolated individually permitted swaps,
    # all active short swaps yield exact class size provided no long switch exists.
    allgs=gadgets(p,len(p)); pairs=0
    for ss in d.values():
      for S in ss:
        m=sum(1<<i for i in S);allS+=1
        if not all(good_pair(p,S,T) for T in ss):continue
        if any((m&g[0]).bit_count()==1 and (m&g[1])!=0 and g not in gs for g in allgs):continue
        if not disjoint:continue
        active=sum((m&g[0]).bit_count()==1 and (m&g[1])!=0 for g in gs)
        assert len(ss)==2**active,(p,S,ss,active)
        good+=1
      pairs+=len(ss)*(len(ss)-1)
    return F(len(d),1<<len(p)),good,allS
for n,count in [(8,40),(10,40),(12,20)]:
  vals=[]; good=tot=0
  for trial in range(count):
    p=list(range(n));R.shuffle(p)
    v,g,t=check(p,1);vals.append(v);good+=g;tot+=t
  print(n, count, float(sum(vals)/count), "exact conditional multiplicity checks",good,"total subsets",tot,flush=True)
from itertools import permutations,product
from math import factorial,comb
checks=0
for f in range(4):
 for r in range(1,4):
  for lens in product(range(1,4),repeat=r):
   if tuple(sorted(lens))!=lens:continue
   h=f+sum(l+1 for l in lens)
   if h>8:continue
   A={i:i for i in range(f)};j=f
   for l in lens:
    A.update({k:k+1 for k in range(j,j+l)});j+=l+1
   count=bad=0
   for order in permutations(range(h)):
    sources=[i for i in order if i in A];targets=[i for i in order if i in A.values()]
    if [A[i] for i in sources]!=targets:continue
    count+=1
    ranks={q:i for i,q in enumerate(order)}
    gaps=[];j=f
    for l in lens:
       lo=min(ranks[j],ranks[j+l]);hi=max(ranks[j],ranks[j+l])
       assert not any(lo<ranks[i]<hi for i in range(f))
       gaps.append(sum(ranks[i]<lo for i in range(f)));j+=l+1
    bad+=len(set(gaps))<len(gaps)
   d=sum(l-1 for l in lens);M=factorial(2*r+d)//(factorial(r)**2*factorial(d))
   bound=factorial(f+r)*2**r*M
   bbound=factorial(f)*factorial(r)*(comb(f+r,r)-(comb(f+1,r) if r<=f+1 else 0))*2**r*M
   assert count<=bound and bad<=bbound,(f,lens,count,bound,bad,bbound)
   checks+=1
print('compatible-order exact checks',checks)
