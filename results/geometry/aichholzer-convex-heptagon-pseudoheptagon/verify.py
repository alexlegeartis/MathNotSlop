#!/usr/bin/env python3
"""Exact certificates for the convex-heptagon or pseudo-triangle theorem.
Integer witness: python3 verify.py witness
Local atlas:     python3 verify.py atlas
First SAT check: python3 verify.py solve 3,4,4,4 all
Other SAT check: python3 verify.py solve 4,3,4,4 all
Use cnf instead of solve for a proof-producing SAT solver.
"""
import sys
from itertools import combinations,combinations_with_replacement,product,permutations
from ctypes import CDLL,c_char_p,c_int,c_uint,c_void_p
from ctypes.util import find_library
from hashlib import sha256
from time import monotonic
from sys import stdout
LOCAL=((21,23,29,30),(21,-29,-30),(30,-31),(-21,-23,30),(-20,-31),(-20,21))
LOCAL_TRIPLES=tuple(combinations(range(7),3))

def ordered_label(triples, a, b, c):
    sign = -1 if ((a > b) + (a > c) + (b > c)) % 2 else 1
    return sign * triples[tuple(sorted((a, b, c)))]


def consistency(n, triples):
    V = tuple(range(n))
    def o(a,b,c): return ordered_label(triples,a,b,c)
    for a,b,c,d in combinations(V,4):
        s=(o(b,c,d),-o(a,c,d),o(a,b,d),-o(a,b,c))
        yield s
        yield tuple(-t for t in s)
    for a in V:
        for b,c,d,e in combinations((j for j in V if j != a),4):
            pairs=((o(a,b,c),o(a,d,e)),(-o(a,b,d),o(a,c,e)),
                   (o(a,b,e),o(a,c,d)))
            for gamma in (-1,1):
                for eps in product((-1,1),repeat=3):
                    yield tuple(z for k,(l,r) in enumerate(pairs)
                                for z in (-eps[k]*l,-gamma*eps[k]*r))


def local_pseudotriangle(word):
    dec={t:j+1 for j,t in enumerate(LOCAL_TRIPLES)}
    def o(a,b,c):
        z=ordered_label(dec,a,b,c)
        return wordsign(word,z)
    for q in permutations(range(3,7)):
        for a,b in combinations_with_replacement(range(5),2):
            cyc=(0,)+q[:a]+(1,)+q[a:b]+(2,)+q[b:]
            if any(o(cyc[i-1],cyc[i],cyc[(i+1)%7]) != (cyc[i]<3)
                   for i in range(7)):
                continue
            cross=False
            for i in range(6):
                a,b=cyc[i],cyc[i+1]
                for j in range(i+2,7):
                    if not i and j==6: continue
                    c,d=cyc[j],cyc[(j+1)%7]
                    if o(a,b,c)!=o(a,b,d) and o(c,d,a)!=o(c,d,b):
                        cross=True
                        break
                if cross: break
            if not cross: return True
    return False


def wordsign(word,literal):
    return bool(word & (1 << (abs(literal)-1))) == (literal > 0)


def atlas():
    triples={t:i+1 for i,t in enumerate(LOCAL_TRIPLES)}
    fixed={triples[(0,1,2)]:True}
    for p in range(3,7):
        fixed[triples[(0,1,p)]]=True
        fixed[triples[(0,2,p)]]=False
        fixed[triples[(1,2,p)]]=True
    for a,b in combinations(range(3,7),2):
        fixed[triples[(0,a,b)]]=True
    free=[x for x in range(1,36) if x not in fixed]
    assert len(free)==16
    base=sum(1<<(x-1) for x,v in fixed.items() if v)
    clauses=[]
    for row in consistency(7,triples):
        if any(x in fixed and fixed[x] or x<0 and -x in fixed and not fixed[-x]
               for x in row): continue
        row=[x for x in row if abs(x) not in fixed]
        mask=sum(1<<(abs(x)-1) for x in row)
        value=sum(1<<(abs(x)-1) for x in row if x<0)
        clauses.append((mask,value))
    total=good=bad=0
    table_digest=sha256()
    for z in range(1<<16):
        word=base|sum(1<<(x-1) for i,x in enumerate(free) if z>>i&1)
        if any(word&mask==value for mask,value in clauses): continue
        total+=1
        pseudo=local_pseudotriangle(word)
        table_digest.update(f"{word:035b}:{int(pseudo)}\n".encode())
        all_six=all(any(wordsign(word,l) for l in row) for row in LOCAL)
        assert pseudo != all_six, (word,pseudo,all_six)
        good+=pseudo
        bad+=not pseudo
    assert (total,good,bad)==(268,174,94)
    print("Local atlas: 268 necessary patterns; 174 have a seven-vertex")
    print("pseudo-triangle, 94 do not. All six necessary clauses verified.")
    print("Local atlas SHA256:", table_digest.hexdigest())


# Exact homogeneous-coordinate 20-point witness.
POINTS = (
    (0, 0, 1), (0, 1, 401), (-19, 1, 403), (-49, 1, 532),
    (-65, 1, 501), (-105, 1, 194), (-107, 1, 137), (-134, 1, 252),
    (-140, 1, 204), (-367, 1, 15), (-373, 1, 1), (-474, 1, 63),
    (-476, 1, 2401), (-562, 1, 86), (-700, 1, 74), (-702, 1, 102),
    (-777, 1, 301), (-827, 1, 333), (-935, 1, 364), (-1000, 1, 401),
)

def witness():
    from collections import Counter
    P=POINTS
    assert all(z>0 for x,y,z in P)
    V=range(len(P))
    def det(i,j,k):
        a,b,c=P[i];d,e,f=P[j];g,h,l=P[k]
        return a*(e*l-f*h)-b*(d*l-f*g)+c*(d*h-e*g)
    triples=tuple(combinations(V,3))
    A={T:det(*T) for T in triples}
    assert min(abs(t) for t in A.values())>0
    def o(a,b,c):
        return (-1 if ((a>b)+(a>c)+(b>c))%2 else 1)*A[tuple(sorted((a,b,c)))]
    inside={}
    for a,b,c in triples:
        q=o(a,b,c)
        X=[d for d in V if d not in (a,b,c) and q*o(a,b,d)>0
            and q*o(b,c,d)>0 and q*o(c,a,d)>0]
        assert len(X)<=4
        inside[a,b,c]=tuple(X)
    masks={T:sum(1<<d for d in X) for T,X in inside.items()}
    hull=set(V)-set().union(*(set(X) for X in inside.values()))
    sevens=0
    for Q in combinations(V,7):
        sevens+=1
        mask=sum(1<<i for i in Q)
        assert any(masks[T]&mask for T in combinations(Q,3)), ('convex heptagon',Q)
    candidates=0
    no_turns=0
    turns=0
    for T,X in inside.items():
        if len(X)!=4:continue
        a,b,c=T
        if o(a,b,c)<0:b,c=c,b
        for D in permutations(X):
            for j,k in combinations_with_replacement(range(5),2):
                Q=(a,)+D[:j]+(b,)+D[j:k]+(c,)+D[k:]
                candidates+=1
                if any((o(Q[i-1],Q[i],Q[(i+1)%7])>0)!=(Q[i] in T)
                       for i in range(7)):
                    no_turns+=1;continue
                turns+=1
                cross=any(o(Q[i],Q[i+1],Q[j])*o(Q[i],Q[i+1],Q[(j+1)%7])<0
                          and o(Q[j],Q[(j+1)%7],Q[i])*o(Q[j],Q[(j+1)%7],Q[i+1])<0
                          for i in range(6) for j in range(i+2,7) if i or j<6)
                assert cross,('seven-vertex pseudo-triangle',Q)
    occ=Counter(map(len,inside.values()))
    print('hull labels:',sorted(hull))
    print('triples:',len(A),'minimum absolute homogeneous determinant:',min(map(abs,A.values())))
    print('triangle occupancy histogram:',sorted(occ.items()))
    print('seven-subsets:',sevens,'convex heptagons: 0')
    print('potential pseudo-triangle cycles:',candidates,'correct turns:',turns,
          'all such cycles crossing')
    assert candidates==360*occ[4] and turns+no_turns==candidates
    print('Witness verified.')

def dimacs(F,nv):
    yield f'p cnf {nv} {len(F)}\n'
    for row in F: yield ' '.join(map(str,row))+' 0\n'

def build(gaps,how='anchor'):
    n=6+sum(gaps)
    N=range(n)
    W=range(1,n)
    H=[0,1]
    for g in gaps:H.append(H[-1]+g+1)
    A=[p for p in W if p not in H]
    assert H[-1]==n-1
    triples=tuple(combinations(N,3))
    signs={t:i+1 for i,t in enumerate(triples)}
    nv=len(signs)
    F=[]
    def var():
        nonlocal nv 
        nv+=1;return nv
    def o(a,b,c):
        s=-1 if ((a>b)+(a>c)+(b>c))%2 else 1
        return s*signs[tuple(sorted((a,b,c)))]
    def atmost(items,lim):
        if len(items)<=lim:return
        prev={}
        for item in items[:-1]:
            cur={}
            for j in range(1,min(len(prev)+1,lim)+1):
                cur[j]=var()
                if j==1:F.append((-item,cur[j]))
                if j in prev:F.append((-prev[j],cur[j]))
                if j-1 in prev:F.append((-item,-prev[j-1],cur[j]))
            if lim in prev:F.append((-item,-prev[lim]))
            prev=cur
        F.append((-items[-1],-prev[lim]))
    for a,b in combinations(W,2):F.append((o(0,a,b),))
    for a,b,c in combinations(H,3):F.append((o(a,b,c),))
    for i,a in enumerate(H):
        b=H[(i+1)%6]
        for p in A:F.append((o(a,b,p),))

    # In a fixed x-order, the four orientation signs on an increasing quadruple
    # (abc,abd,acd,bcd) switch at most once.
    forbidden=[bs for bs in product((-1,1),repeat=4)
               if sum(a!=b for a,b in zip(bs,bs[1:]))>1]
    for a,b,c,d in combinations(W,4):
        t=(o(a,b,c),o(a,b,d),o(a,c,d),o(b,c,d))
        for z in forbidden:F.append(tuple(-p*s for p,s in zip(t,z)))

    # Membership variables only for candidates inside the x-span of T.
    # For triangles through the pivot the only unknown side is the finite chord.
    ins={}
    for a,b,c in triples:
        T=(a,b,c)
        possible=range((b if a==0 else a)+1,c)
        vals=[]
        for p in possible:
            if p==b:continue
            if a==0:t=o(b,c,p)
            else:
                t=var();s=o(a,b,c);sides=(o(a,b,p),o(b,c,p),o(c,a,p))
                for x in sides:F.extend(((-t,-s,x),(-t,s,-x)))
                F.append((t,-s,*(-x for x in sides)))
                F.append((t,s,*sides))
            ins[T,p]=t;vals.append(t)
        atmost(vals,4)
    for i,g in enumerate(gaps):
        T=(0,H[i+1],H[i+2])
        for p in range(T[1]+1,T[2]):F.append((ins[T,p],))
    # Every hull triangle occurs in a four-triangle triangulation, with all other
    # three occupancies <= 4. Hence this triangle has at least sum(gaps)-12 points.
    for T in combinations(H,3):
        vals=[ins[T,p] for p in A if (T,p) in ins]
        lo=sum(gaps)-12
        if lo>0:
            if len(vals)<lo:F.append(())
            else:F.extend(combinations(vals,len(vals)-lo+1))

    # Exact-length increasing cups/caps, indexed by start and last edge.
    # M denotes attainability between fixed first/last labels. Length 2 is free.
    M={};C={}
    for d in (1,-1):
        lim=6 if d==1 else 7
        for i,k in combinations(W,2):
            for r in range(3,min(lim,k-i+1)+1):M[d,i,k,r]=var()
        for i,j,k in combinations(W,3):
            for r in range(3,min(lim,j-i+2)+1):
                s=var();C[d,i,j,k,r]=s
                F.append((-s,M[d,i,k,r]))
                if r==3:F.append((-d*o(i,j,k),s))
        for i,a,j,k in combinations(W,4):
            for r in range(3,min(lim-1,a-i+2)+1):
                F.append((-C[d,i,a,j,r],-d*o(a,j,k),C[d,i,j,k,r+1]))
    for i,k in combinations(W,2):
        for d,r in [(1,6),(-1,7)]:
            if (d,i,k,r) in M:F.append((-M[d,i,k,r],))
        for r,s in [(3,6),(4,5),(5,4)]:
            if (1,i,k,r) in M and (-1,i,k,s) in M:
                F.append((-M[1,i,k,r],-M[-1,i,k,s]))

    # Six-clause pseudotriangle exclusion. At the anchor, the angular order
    # of any four interior points is the fixed x-order. Only hull triangles for now.
    for T in combinations(H,3):
        if how=='none':continue
        a,b,c=T
        if a!=0 and how=='anchor':continue
        for S in combinations((p for p in A if (T,p) in ins),4):
            guard=[-ins[T,p] for p in S]
            for D in ([S] if a==0 else permutations(S)):
                q=(*T,*D)
                guards=guard+([-o(a,D[i],D[i+1]) for i in range(3)] if a else [])
                for row in LOCAL:
                    F.append(tuple(guards+[(1 if v>0 else -1) *
                        o(*(q[j] for j in LOCAL_TRIPLES[abs(v)-1])) for v in row]))
    return nv,F,H,A,signs

def solve(F, nv):
    path = find_library("z3")
    if path is None:
        raise SystemExit("Cannot find libz3; use DIMACS mode with a SAT solver.")
    z3 = CDLL(path)
    p = c_void_p
    ptr = p * max(map(len, F))
    functions = (
        ("Z3_mk_config", p, []),
        ("Z3_mk_context", p, [p]),
        ("Z3_del_config", None, [p]),
        ("Z3_mk_tactic", p, [p, c_char_p]),
        ("Z3_mk_solver_from_tactic", p, [p, p]),
        ("Z3_solver_inc_ref", None, [p, p]),
        ("Z3_mk_int_symbol", p, [p, c_int]),
        ("Z3_mk_bool_sort", p, [p]),
        ("Z3_mk_const", p, [p, p, p]),
        ("Z3_mk_not", p, [p, p]),
        ("Z3_mk_or", p, [p, c_uint, p]),
        ("Z3_solver_assert", None, [p, p, p]),
        ("Z3_solver_check", c_int, [p, p]),
        ("Z3_solver_dec_ref", None, [p, p]),
        ("Z3_del_context", None, [p]),
    )
    for name, result, args in functions:
        f = getattr(z3, name)
        f.restype = result
        f.argtypes = args
    config = z3.Z3_mk_config()
    ctx = z3.Z3_mk_context(config)
    z3.Z3_del_config(config)
    s = z3.Z3_mk_solver_from_tactic(ctx, z3.Z3_mk_tactic(ctx, b"sat"))
    z3.Z3_solver_inc_ref(ctx, s)
    b = z3.Z3_mk_bool_sort(ctx)
    nodes = [None] + [z3.Z3_mk_const(ctx, z3.Z3_mk_int_symbol(ctx, i), b)
                      for i in range(1, nv + 1)]
    neg = [None] + [z3.Z3_mk_not(ctx, t) for t in nodes[1:]]
    buf = ptr()
    for clause in F:
        if len(clause) == 1:
            x, = clause
            disj = nodes[x] if x > 0 else neg[-x]
        else:
            for j, x in enumerate(clause):
                buf[j] = nodes[x] if x > 0 else neg[-x]
            disj = z3.Z3_mk_or(ctx, len(clause), buf)
        z3.Z3_solver_assert(ctx, s, disj)
    result = z3.Z3_solver_check(ctx, s)
    z3.Z3_solver_dec_ref(ctx, s)
    z3.Z3_del_context(ctx)
    return result



def main():
    mode=sys.argv[1]
    if mode=='witness':
        witness()
        return
    if mode=='atlas':
        atlas()
        return
    gaps=tuple(map(int,sys.argv[2].split(',')))
    how=sys.argv[3] if len(sys.argv)>3 else 'anchor'
    nv,F,H,A,S=build(gaps,how)
    if mode=='cnf':
        stdout.writelines(dimacs(F,nv));return
    Hs=sha256()
    for row in dimacs(F,nv):Hs.update(row.encode())
    print('gaps',gaps,'mode',how,'hull',H,'variables',nv,'clauses',len(F),'sha256',Hs.hexdigest(),flush=True)
    t=monotonic()
    if any(not row for row in F):print('UNSAT (empty clause)');return
    r=solve(F,nv)
    print({-1:'UNSAT',0:'UNKNOWN',1:'SAT'}[r],f'{monotonic()-t:.3f} seconds',flush=True)
if __name__=='__main__':main()
