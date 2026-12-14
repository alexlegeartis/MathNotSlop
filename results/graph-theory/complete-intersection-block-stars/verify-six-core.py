from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import json
import sympy as sp

x=sp.Symbol("x")
r=sp.Symbol("r")
# Rebuild all maximal intersecting up-sets by branching on complementary pairs.
full=(1<<64)-1
inside=[sum(1<<j for j in range(64) if j&i==i) for i in range(64)]
outside=[sum(1<<j for j in range(64) if j&i==0) for i in range(64)]
def walk(T,F):
  avail=full^(T|F)
  if not avail:yield T;return
  i=(avail&-avail).bit_length()-1
  for a in (i,63-i):
    t=T|inside[a]; f=F|outside[a]
    if not(t&f):yield from walk(t,f)
T=set(walk(0,0))
assert len(T)==2646 and 0 not in T
perm=[[sum(1<<p[j] for j in range(6) if v>>j&1) for v in range(64)] for p in permutations(range(6))]
reps=[]
while T:
 v=min(T); M=[i for i in range(64) if v>>i&1]
 O={sum(1<<p[i] for i in M) for p in perm};assert O<=T
 T-=O;reps.append(v)
assert len(reps)==30

data=json.loads((Path(__file__).parent/'certificates.json').read_text())
def sign_poly(z,positive):
 p=sp.Poly(z,r)
 if p.is_zero:return not positive
 t=p.as_expr().subs(r,x+6).expand()
 P=sp.Poly(t,x)
 if all(c>=0 for c in P.all_coeffs()):
  return P.eval(0)>0 if positive else True
 # Exact Sturm root count, including the endpoint; no sampled points.
 v=P.eval(0)
 return (v>0 if positive else v>=0) and P.eval(1)>0 and P.count_roots(0,sp.oo)==int(v==0)

def verify(file,lower):
 nchecked=0
 for i,t in enumerate(reps):
  terms=file[str(i)]; accum=[0]*64;stars=0
  for key,expr in terms:
   c=sp.sympify(expr,locals={'r':r})
   if lower==6:
    a,b=sp.fraction(sp.cancel(c))
    if sp.Poly(b,r).eval(6)<0:a,b=-a,-b
    assert sign_poly(a,False) and sign_poly(b,True),(i,key,expr)
   else:assert c>=0 and not c.has(r)
   nchecked+=1
   if key[0]=='star':
    stars+=c
    for v in range(64):accum[v]+=c*int(v>>key[1]&1)
   elif key[0]=='slack':accum[key[1]]-=c
   else:
    K,S,U=key
    u=S.bit_count()
    assert S&K==S and U&K==U and S&U==S and U.bit_count()==u+1
    assert 0<=lower-u<=2*lower-K.bit_count() and 0<=lower-u-1<=2*lower-K.bit_count()
    rr=r if lower==6 else lower
    for v in range(64):
     if v&K==U:accum[v]+=c*(rr-K.bit_count()+u+1)
     if v&K==S:accum[v]-=c*(rr-u)
  assert sp.cancel(stars-1)==0
  for v in range(64):
   if lower<6 and v.bit_count()>lower:continue
   assert sp.cancel(accum[v]-((t>>v)&1))==0,(lower,i,v)
 print('r>=6' if lower==6 else 'r='+str(lower),len(reps),'orbits;',nchecked,'nonnegative certificate terms: PASS',flush=True)
for k in [3,4,5]:verify(data['fixed'][str(k)],k)
verify(data['rank>=6'],6)
