#!/usr/bin/env python3
"""Exact < 1/20 interior-cell bound for the five-vertex Y gluings."""
import sympy as s
from itertools import combinations

x=s.symbols("x")
Q=s.Rational

def q(p):
    return s.cancel(p)

def geom(D,apex):
    other = [v for v in range(5) if v not in apex]
    def l(i,j):
        return D[tuple(sorted((i,j)))]
    a,b,c=other
    G=s.Matrix([[l(a,b),(l(a,b)+l(a,c)-l(b,c))/2],
                [(l(a,b)+l(a,c)-l(b,c))/2,l(a,c)]])
    d=q(G.det()); assert d != 0
    P=[]; H=[]
    for k in apex:
        rv=s.Matrix([(l(a,k)+l(a,b)-l(b,k))/2,
                     (l(a,k)+l(a,c)-l(c,k))/2])
        b0,c0=map(q,G.inv()*rv)
        P.append([q(1-b0-c0),b0,c0])
        H.append(q(l(a,k)-(rv.T*G.inv()*rv)[0]))
    C=[q(u*u*H[1]-v*v*H[0]) for u,v in zip(P[0],P[1])]
    M,N=q(d*H[0]),q(d*H[1])
    K=q(Q(9,100)-M-N)
    return [d],H,P,C,K,q(K*K-4*M*N)

def data(case):
    A,B,C,D=(0,0),(1,0),(1,1),(0,1)
    M=(Q(1,2),0)
    if case=='opposite':
        Q0=(1-x,1); N=(1,(1+x)/2); P=(0,1-x/2)
        Cp=(1,x); Dp=(0,1-x)
        points=[A,M,B,Cp,N,C,Q0,D,P,Dp]
        ids=[None,0,None,3,1,3,None,4,2,4]
        edges=[(1,4),(1,3),(1,9),(4,8),(4,5),(4,9),(8,5),(8,7)]
        special=(0,2,((-x/2,1-x),M))
        absent=(3,4)
    else:
        N=(1,x/2); Q0=(1,x); P=((1-x)/2,1)
        Cp=(0,1-x); Dp=(1-x,1)
        points=[A,M,B,N,Q0,C,Dp,P,D,Cp]
        ids=[None,0,None,1,None,3,4,2,4,3]
        edges=[(1,3),(1,7),(1,9),(3,5),(3,6),(7,9),(7,8)]
        special=None
        if case=='same1':
            edges += [(3,7),(5,6)]
            absent=(0,4)
        elif case=='same2':
            edges += [(1,6),(5,6)]
            absent=(1,2)
        elif case=='same3':
            edges += [(1,6)]
            special=(1,2,((1-x,(3-x)/2),N))
            absent=(3,4)
        else: raise ValueError(case)
    def sq(p,q0):return s.expand(sum((u-v)**2 for u,v in zip(p,q0)))
    L={}
    for i,j in edges:
        a,b=sorted((ids[i],ids[j]))
        assert a!=b and (a,b) not in L
        L[a,b]=sq(points[i],points[j])
    if special:
        a,b,pp=special
        assert (a,b) not in L
        L[a,b]=sq(*pp)
    assert set(L)==set(combinations(range(5),2))-{absent}
    return geom(L,absent),L

def sign(p,t):
    r=p.subs(x,t)
    assert r.is_rational and r not in [s.zoo,s.nan]
    return (1 if r>0 else -1 if r<0 else 0)

def bary_positive(u,v,c,t):
    a,b,k=sign(u,t),sign(v,t),sign(c,t)
    if a>=0 and b>=0: return max(a,b)>0
    if a<=0 and b<=0: return False
    return a*k>0

def topology(data,t):
    D,H,P,C,K,B=data
    if not all(sign(z,t)==1 for z in D+H):return False
    return all(bary_positive(u,v,c,t) for u,v,c in zip(P[0],P[1],C))

def certify(cases,lo,hi):
    shapes=[data(c)[0] for c in cases]
    polys=set()
    for D,H,P,C,K,B in shapes:
        for r in [*D,*H,*P[0],*P[1],*C,K,B]:
            for p in s.cancel(r).as_numer_denom():
                if not p: continue # identically-zero sign never changes
                polys.update(s.Poly(f,x).monic().as_expr() for f,e in s.factor_list(p,x)[1])
    cuts=[]
    for p in polys:
        f=s.Poly(p,x)
        intv=f.intervals(inf=lo,sup=hi,eps=Q(1,10**14))
        assert len(intv)==f.count_roots(lo,hi)
        for (a,b),m in intv:
            assert m==1 and f.count_roots(a,b)==1
            if (a,b) in [(lo,lo),(hi,hi)]:continue
            assert lo<a<=b<hi
            cuts.append((a,b,p))
    cuts.sort()
    assert all(cuts[i][1]<cuts[i+1][0] for i in range(len(cuts)-1))
    cuts=[(lo,lo,None)]+cuts+[(hi,hi,None)]
    selected=[]
    for (a,b,_),(c,d,_) in zip(cuts,cuts[1:]):
        t=(b+c)/2
        feasible=[]
        for label,dt in zip(cases,shapes):
            if topology(dt,t):
              assert sign(dt[-2],t)==1 and sign(dt[-1],t)==1, (label,t)
              feasible.append(label)
        assert feasible, (t, cases)
        selected.append((b,feasible))
    regimes=[]
    for b,opts in selected:
      if not regimes or opts!=regimes[-1][1]:regimes.append((b,opts))
    print(cases,len(cuts)-1,'cells; volume < 1/20 on every cell; convex regimes:',
          [(float(a),opts)for a,opts in regimes])
    return selected

if __name__=='__main__':
    certify(["same1","same2","same3"],Q(0),Q(1))
    certify(["opposite"],Q(0),Q(1,2))
    print("Exact five-vertex verification passed.")
