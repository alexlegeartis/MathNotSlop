from fractions import Fraction as F
V=[tuple(map(F,p)) for p in [(0,6),(0,3),(1,1),(3,0),(6,3),(6,6)]]
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def area(L): return abs(sum(cross(a,b) for a,b in zip(L,L[1:]+L[:1])))/2
def clip(L,f):
    T=[]
    for a,b in zip(L,L[1:]+L[:1]):
        A,B=f(a),f(b)
        if A>=0: T.append(a)
        if (A<0<B) or (B<0<A):
            t=A/(A-B)
            T.append(tuple(x+t*(y-x) for x,y in zip(a,b)))
    return T
assert area(V)==F(57,2)
S=[]
for i,a in enumerate(V):
    b=V[(i+1)%len(V)]
    d=sub(b,a)
    assert all(cross(d,sub(v,a))>0 for v in V if v!=a and v!=b)
    r=dot(d,d)
    L=clip(V,lambda x:dot(sub(x,a),d))
    L=clip(L,lambda x:r-dot(sub(x,a),d))
    S.append(area(L))
assert S==[F(18),F(55,4),F(55,4),F(45,2),F(18),F(57,2)]
assert 2*sum(S)/area(V)==F(458,57)
print("Exact mean:",2*sum(S)/area(V),"; strip areas:",S)
