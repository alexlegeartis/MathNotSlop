from math import prod
import sympy as S
t,z=S.symbols("t z")
Q=S.Rational
rows={
  1:(1,1,t,Q(1),[-1],[],[7]),
  2:(t,1,t+1,-Q(1,2),[-1/t,-1/(t+1),1],[1],[5,7]),
  3:(-t,-1,t*(t+1),-Q(3,2),[-1/t,1,-1/(t+1)],[],[5]),
  5:(-t*t,-t,(t+1)*(t*t+t+1),Q(1),[-1/t,-t/(t*t+t+1),t/(t+1),1,-1/(t+1)],[],[5]),
  6:(t*t+1,-t,t*t-t+1,Q(2),[t/(t*t+1),1,t/(t*t-t+1),t,1/t],[1],[5,7]),
  7:(t*t+t+1,-t*(t+1),1,Q(2),[t*(t+1)/(t*t+t+1),1,t,-t-1,t*(t+1),(t+1)/t,t/(t+1)],[1,t,-t-1],[5]),
}
expected_counts={1:3,2:5,3:5,5:7,6:7,7:9}
def mod(q,p):
    q=Q(q)
    return int(q.p)*pow(int(q.q),-1,p)%p
def specialize(q,t0):
    return S.cancel(S.sympify(q).subs(t,t0))
def finite_periods(a,b,d,p):
    a,b,d=(mod(s,p) for s in (a,b,d))
    assert b*d%p
    def f(x):
        return p if x==0 else 0 if x==p else (a*x+b)*pow(d*x*x,-1,p)%p
    cyc=set()
    for x in range(p+1):
        path=[x]
        while (y:=f(path[-1])) not in path: path.append(y)
        c=path[path.index(y):]
        j=c.index(min(c))
        cyc.add(tuple(c[j:]+c[:j]))
    detail=[];periods=set()
    for c in sorted(cyc):
        m=len(c)
        u=(0 if 0 in c else prod(-(a*x+2*b)*pow(d*x**3,-1,p)%p for x in c)%p)
        r=next((k for k in range(1,p) if pow(u,k,p)==1),0)
        detail.append((tuple("inf" if x==p else x for x in c),u,r))
        periods.add(m)
        if r: periods.add(m*r)
    return periods,detail
def witness(poly,t0):
    poly=S.Poly(specialize(poly,t0),z)
    assert poly.degree()>0
    for p0 in S.primerange(3,100):
        p=int(p0)
        if t0.q%p==0: continue
        try:
            coeff=[mod(q,p) for q in poly.all_coeffs()]
        except ValueError:
            continue
        def ev(x):
            s=0
            for q in coeff:s=(x*s+q)%p
            return s
        if coeff[0] and all(ev(x) for x in range(p)):return p,coeff
    raise AssertionError(poly)
for i,(a,b,d,t0,vs,fs,ps) in rows.items():
    a,b,d=map(S.sympify,(a,b,d))
    # None denotes infinity. Identity and specialization of all finite marks.
    G=[None,S.Integer(0)]+list(map(S.cancel,vs))
    G0=[None if v is None else specialize(v,t0) for v in G]
    assert len(G)==len(set(G))==len(set(G0))==expected_counts[i]
    def f(v):
        return S.Integer(0) if v is None else None if v==0 else S.cancel((a*v+b)/(d*v*v))
    g={v:f(v) for v in G}
    assert set(g.values())<=set(G)
    def extract(expr, roots):
        num=S.Poly(S.cancel(expr),z,domain=S.QQ.frac_field(t))
        den=S.Poly(prod(z-v for v in roots),z,domain=S.QQ.frac_field(t))
        return num.exquo(den).as_expr()
    fix=extract(d*z**3-a*z-b,fs)
    W=[]
    if S.degree(fix,z)>0:W.append(("fixed",*witness(fix,t0)))
    # Nonzero finite targets have two distinct preimages, or none marked.
    for v in G:
        par=[x for x in G if g[x]==v]
        if v is None: assert par==[0]; continue
        if v==0: assert set(par)=={None,S.cancel(-b/a)};continue
        assert len(par) in (0,2)
        h=d*v*z*z-a*z-b
        if not par:W.append((str(v),*witness(h,t0)))
        else: assert all(S.cancel(h.subs(z,u))==0 for u in par)
    P=set(ps)|{p for _,p,_ in W}; moduli={}
    for p in ps:
        res,detail=finite_periods(*(specialize(q,t0) for q in (a,b,d)),p)
        moduli[p]=res
        print(f"R2P{i}, p={p}: {detail}; possible rational periods {sorted(res)}")
    assert set.intersection(*moduli.values())<={1,2}
    print(f"  seed {t0}, moduli {sorted(P)}, product {prod(P)}, no-root polynomial reductions {W}")
print("PASS: all six arithmetic progressions give exact portraits for every positive integer index.")
