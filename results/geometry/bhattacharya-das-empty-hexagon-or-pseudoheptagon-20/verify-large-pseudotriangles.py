#!/usr/bin/env python3
"""Exact pseudo-triangle census in Overmars's published 29-point set."""
from collections import Counter
from functools import cmp_to_key
from itertools import combinations
P=[(436,535),(434,552),(453,542),(410,539),(392,575),(416,550),(426,526),(366,552),
(446,565),(458,526),(489,537),(374,525),(449,518),(492,502),(396,613),(306,592),
(450,498),(371,487),(552,502),(496,579),(310,531),(754,697),(516,467),(22,531),
(16,743),(777,194),(1,1260),(1259,320),(37,0)]

def max_empty_pseudo(H,min_middle=0):
 P=[(*q,1) if len(q)==2 else q for q in H]
 n=len(P);V=range(n);D={};low=None
 for a,b,c in combinations(V,3):
  x,y,z=P[a];u,v,w=P[b];r,s,t=P[c]
  f=x*(v*t-w*s)-y*(u*t-w*r)+z*(u*s-v*r)
  assert f
  low=abs(f) if low is None else min(low,abs(f))
  d=(1 if f>0 else -1)
  D[a,b,c]=D[b,c,a]=D[c,a,b]=d
  D[a,c,b]=D[b,a,c]=D[c,b,a]=-d
 pos={(a,b):sum(1<<x for x in V if x not in (a,b) and D[a,b,x]>0) for a in V for b in V if a!=b}
 def tri(a,b,c):
  return pos[a,b]&pos[b,c]&pos[c,a] if D[a,b,c]>0 else pos[b,a]&pos[c,b]&pos[a,c]
 def bits(z):
  while z:
   t=z&-z;yield t.bit_length()-1;z^=t
 # Side order is decreasing polar angle around a, entirely within
 # the angle between ab and the other side of the hull triangle.
 def pockets(a,b,S):
  L=tuple(sorted(bits(S),key=cmp_to_key(lambda x,y:D[a,x,y])))
  C={0:()}
  def grow(J,start,M):
   if J:
    i=J[-1]
    if D[J[-2] if len(J)>1 else a,i,b]<0:
     W=M|tri(a,i,b)
     assert W not in C and (W & S)==W,(J,C.get(W))
     C[W]=J
   for idx in range(start,len(L)):
    k=L[idx]
    if not J:grow((k,),idx+1,1<<k);continue
    i=J[-1]
    if D[J[-2] if len(J)>1 else a,i,k]<0:
     grow((*J,k),idx+1,M|tri(a,i,k)|(1<<k))
  grow((),0,0);return C
 counts=Counter()
 global_pairs=global_triples=0
 record=[]
 goodtri=0
 for i,j,k in combinations(V,3):
  a,b,c=(i,j,k) if D[i,j,k]>0 else (i,k,j)
  S=tri(a,b,c)
  if S.bit_count()<min_middle:continue
  goodtri+=1
  G=(pockets(a,b,S),pockets(b,c,S),pockets(c,a,S))
  K=(a,b,c)
  sort_idx=sorted(range(3),key=lambda t:len(G[t]))
  (ga,gb,gc)=[G[z] for z in sort_idx]
  for i in ga:
   for j in gb:
    global_pairs+=1
    if i&j:continue
    k=S^i^j
    if k not in gc:continue
    global_triples+=1
    H1=[None]*3
    for z,chain in zip(sort_idx,(ga[i],gb[j],gc[k])):H1[z]=chain
    Z=(a,*H1[0],b,*H1[1],c,*H1[2])
    m=len(Z)
    if any(D[Z[s-1],q,Z[(s+1)%m]]!=(1 if q in K else -1) for s,q in enumerate(Z)):continue
    Ed=tuple(zip(Z,Z[1:]+Z[:1]))
    if any(D[a,b,c]!=D[a,b,d] and D[c,d,a]!=D[c,d,b] for (a,b),(c,d) in combinations(Ed,2)
           if len({a,b,c,d})==4):continue
    counts[m]+=1
    if len(Z)>len(record):record=list(Z)
 print("EXACT",n,"min",low,"eligible triangles",goodtri,"pocket pairs",global_pairs,
       "exact covers",global_triples,"length histogram",dict(sorted(counts.items())),"record",record,flush=True)
 return low, goodtri, global_pairs, global_triples, counts, record

def check_hexagon_holes(P):
    n=len(P)
    D={}
    for a,b,c in combinations(range(n),3):
        x,y=P[a];u,v=P[b];r,s=P[c]
        z=(u-x)*(s-y)-(v-y)*(r-x)
        assert z
        t=1 if z>0 else -1
        D[a,b,c]=D[b,c,a]=D[c,a,b]=t
        D[a,c,b]=D[c,b,a]=D[b,a,c]=-t
    T={}
    for a,b,c in combinations(range(n),3):
        t=D[a,b,c]
        T[a,b,c]=sum(1<<i for i in range(n) if i not in (a,b,c)
                     and D[a,b,i]==D[b,c,i]==D[c,a,i]==t)
    convex=0
    for Q in combinations(range(n),6):
        M=sum(1<<i for i in Q);I=0
        for p in combinations(Q,3):
            I |= T[p]
            if I&M:break
        else:
            convex+=1
            assert I,("empty six-gon",Q)
    assert convex==5335
    print("475020 six-subsets; 5335 convex; no empty hexagon")

if __name__=="__main__":
    check_hexagon_holes(P)
    low,m,pairs,covs,hist,record=max_empty_pseudo(P,5)
    assert (low,m,pairs,covs)==(2,875,843789,58331)
    assert all(hist[k]==v for k,v in ((8,13907),(9,6722),(10,1820),(11,246),(12,15)))
    assert len(record)==12 and max(hist)==12

