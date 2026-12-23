X = [(21,0,1), (9,6,-2), (-12,6,-3), (-21,0,1), (-6,-6,2), (12,-6,0)]
cert = [
    ((0,1,3),(3,11,2),(0,1,0),(-252,-504,-1008)),
    ((0,1,5),(9,3,4),(1,0,0),(378,1008,684)),
    ((0,3,4),(2,3,11),(0,0,1),(-504,-756,-504)),
    ((0,4,5),(3,2,11),(1,0,1),(-684,-1044,-504)),
    ((1,2,3),(2,11,3),(0,1,1),(-252,-522,-882)),
    ((1,2,5),(12,2,2),(1,0,0),(378,882,720)),
    ((2,3,4),(6,6,4),(0,1,0),(756,522,36)),
    ((2,4,5),(1,14,1),(0,1,0),(1044,720,36)),
]
F = {entry[0] for entry in cert}
add = lambda u,v: tuple(x+y for x,y in zip(u,v))
mul = lambda k,u: tuple(k*x for x in u)
sub = lambda u,v: add(u,mul(-1,v))
dot = lambda u,v: sum(x*y for x,y in zip(u,v))
det2 = lambda u,v: u[0]*v[1]-u[1]*v[0]
det3 = lambda u,v,w: det2(u,v)*w[2]-det2(u,w)*v[2]+det2(v,w)*u[2]
def negative(a,b,NC,ND):
    if a <= 0 and b <= 0:
        return a < 0 or b < 0
    if a >= 0 and b >= 0:
        return False
    return (a < 0) == (a*a*NC > b*b*ND) and a*a*NC != b*b*ND
for t,w,sides,ds in cert:
    a,b,c = (X[i] for i in t)
    e,f = sub(b,a), sub(c,a)
    actual = tuple(det3(e,f,sub(X[i],a)) for i in range(6) if i not in t)
    assert actual == ds and (min(ds) > 0 or max(ds) < 0)
    assert det2(e,f) > 0
    g = sum(w)
    assert g == 16 and min(w) > 0
    Y = tuple(sum(w[j]*X[t[j]][k] for j in range(3)) for k in range(3))
    for j,side in enumerate(sides):
        ia,ib,ic = t[j], t[(j+1)%3], t[(j+2)%3]
        other, = [v for v in F if v != t and ia in v and ib in v]
        id, = set(other)-{ia,ib}
        A,B,C,D = (X[i] for i in (ia,ib,ic,id))
        e,c,d = sub(B,A),sub(C,A),sub(D,A)
        L,mc,md = dot(e,e),dot(e,c),dot(e,d)
        NC,ND = L*dot(c,c)-mc*mc,L*dot(d,d)-md*md
        assert NC > 0 and ND > 0
        U,V = add(mul(L,A),mul(md,e)),sub(mul(L,c),mul(mc,e))
        if side == 0:
            D1 = sub(Y,mul(g,B))
            alpha,beta = det2(sub(U,mul(L,B)),D1),det2(V,D1)
        else:
            D1 = sub(Y,mul(g,A))
            alpha,beta = det2(sub(mul(L,A),U),D1),-det2(V,D1)
        assert negative(alpha,beta,NC,ND)
print('8 facets and 24 strict inward-fold exclusions verified')
