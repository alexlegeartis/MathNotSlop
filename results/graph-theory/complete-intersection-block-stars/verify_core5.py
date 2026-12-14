"""Exact nine-term certificate; the symbolic identity holds for every r >= 3."""
import sympy as S
from itertools import permutations

r = S.Symbol("r")
terms = [
    (7, 1, 3, (r-3)/(2*(r-1)*(2*r-3))),
    (7, 2, 3, 3/(2*(2*r-3))),
    (7, 4, 5, 1/(r-1)),
    (11, 2, 10, (r-3)/(2*(r-1)*(2*r-3))),
    (15, 6, 14, r/(2*(r-2)*(2*r-3))),
    (15, 10, 14, (r-3)/((r-2)*(2*r-3))),
    (23, 1, 17, 3/(2*(2*r-3))),
    (31, 6, 22, 3/(2*(r-2))),
    (31, 17, 25, 3/(2*(r-2))),
]
for m,a,b,c in terms:
    s=a.bit_count()
    assert a&m==a and b&m==b and a&b==a and b.bit_count()==s+1
    assert 0<=3-s<=6-m.bit_count() and 0<=2-s<=6-m.bit_count()
    n,d=map(lambda x:S.Poly(x.subs(r,r+3),r), S.fraction(c))
    assert min(n.all_coeffs())>=0 and min(d.all_coeffs())>=0 and d.eval(0)>0

blocks=[3,5,14,22,25]  # 12, 13, 234, 235, 145
for v in range(32):
    in_rule=any(v&u==u for u in blocks)
    wanted=3*int(in_rule)-(v&7).bit_count()
    expression=sum(c*((r-m.bit_count()+a.bit_count()+1)*int(v&m==b)
                       -(r-a.bit_count())*int(v&m==a)) for m,a,b,c in terms)
    assert S.cancel(expression-wanted)==0

def ideals(m):
    if not m:return [0,1]
    prior=ideals(m-1); half=1<<(m-1)
    return [a+(b<<half) for a in prior for b in prior if b&~a==0]

def upset(antichain):return sum(1<<v for v in range(32) if any(v&u==u for u in antichain))
def permuted(u,p):return sum(1<<p[j] for j in range(5) if u>>j&1)
actual={((1<<32)-1)^J for J in ideals(5) if sum(1<<(31-u) for u in range(32) if J>>u&1)==((1<<32)-1)^J}
representatives=[[1],[3,5,6],[3,5,9,14],[3,5,9,17,30],blocks,
                 [3,13,14,21,22,25,26],[v for v in range(32) if v.bit_count()==3]]
assert actual=={upset([permuted(u,p) for u in a]) for a in representatives for p in permutations(range(5))}
print('81 maximal patterns, seven orbits, 32 exact rational-function coefficient checks: PASS')
