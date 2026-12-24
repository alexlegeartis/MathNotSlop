from itertools import product, combinations
w=[2,0,1,0,0,1,0,1,0,1,1,0,1,0,0,3]
pts=list(product([0,1],repeat=4))
assert sum(w)==11
def upper_sets(dim):
    p=list(product([0,1],repeat=dim))
    for m in range(1<<len(p)):
        u={a for i,a in enumerate(p) if (m>>i)&1}
        if all(not all(x<=y for x,y in zip(a,b)) or b in u for a in u for b in p):
            yield u
def mass(ix,U):
    return sum(wi for pt,wi in zip(pts,w) if tuple(pt[i] for i in ix) in U)
checks=0
for k in (1,2,3):
    for I in combinations(range(4),k):
        J=tuple(i for i in range(4) if i not in I)
        for U in upper_sets(k):
            for V in upper_sets(4-k):
                a=mass(I,U); b=mass(J,V)
                t=sum(wi for pt,wi in zip(pts,w) if tuple(pt[i] for i in I) in U and tuple(pt[i] for i in J) in V)
                assert 11*t-a*b>=0
                checks+=1
e=[2*p[2]+p[1]+p[3]>=2 for p in pts]
f=[2*p[0]+p[1]+p[3]>=3 for p in pts]
a=sum(v for v,u in zip(w,e) if u)
b=sum(v for v,u in zip(w,f) if u)
c=sum(v for v,u,z in zip(w,e,f) if u and z)
assert (checks,a,b,c,11*c-a*b)==(696,7,5,3,-2)
print("PASS: all 696 complementary upsets; overlapping covariance -2/121")
