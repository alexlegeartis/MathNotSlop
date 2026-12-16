from itertools import combinations
from math import gcd,lcm
from collections import Counter

# Exact cyclotomic check of the example in Appendix C.
q,r=3,11
A={(i+3*u,i+11*k) for i in range(2) for u in range(27) for k in range(11)}
A|={(2+3*h+9*l,2+h+3*l+11*k+121*y)
    for h in range(3) for l in range(3) for k in range(11) for y in range(11)}
assert len(A)==1683
D={lcm(81//gcd(81,a-c),1331//gcd(1331,b-d))
   for (a,b),(c,d) in combinations(A,2)}
assert D=={3,9,11,27,121,363,1089,3267,11979,35937,107811}
def remainder(p,t,D):
    """Reduce coefficients mod the cyclotomic of exact prime power t."""
    if t==1:
        return [(0,1)]
    n=t//p
    s=D%t
    return [(s,1)] if s<(p-1)*n else [(s%n+j*n,-1) for j in range(p-1)]
def evaluate(d):
    u=1
    while d%(q*u)==0: u*=q
    v=d//u
    C=Counter()
    for a,b in A:
        for x,s in remainder(q,u,a):
            for y,t in remainder(r,v,b):
                C[x,y]+=s*t
    return {xy:i for xy,i in C.items() if i}
assert all(all(i%2==0 for i in evaluate(d).values()) for d in D)
assert evaluate(3)=={(0,0):-792,(1,0):-792}
print('Appendix C: 1683 points, 11 difference orders, every binary zero; exact nonzero order-3 coefficient.')

