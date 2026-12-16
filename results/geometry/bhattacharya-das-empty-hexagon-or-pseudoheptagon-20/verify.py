#!/usr/bin/env python3
"""Exact arithmetic/CNF inputs for the empty hexagon or pseudo-heptagon.

Usage:
  python3 verify.py witness
  python3 verify.py atlas
  python3 verify.py cnf > case20.cnf
No solver is used to reproduce these inputs or witness counts.
"""
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from hashlib import sha256

LOCAL = ((21,23,29,30),(21,-29,-30),(30,-31),(-21,-23,30),(-20,-31),(-20,21))
LOCAL_TRIPLES = L3 = tuple(combinations(range(7),3))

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
    for q in permutations(range(1,7)):
        cyc=(0,)+q
        if any(o(cyc[i-1],cyc[i],cyc[(i+1)%7]) != (cyc[i]<3)
               for i in range(7)):
            continue
        if any(o(a,b,c)!=o(a,b,d) and o(c,d,a)!=o(c,d,b)
               for (a,b),(c,d) in combinations(zip(cyc,cyc[1:]+cyc[:1]),2)
               if len({a,b,c,d})==4):
            continue
        return True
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


def build(n, anchor=False):
    # By an oriented projective transformation with a hull vertex as pivot,
    # every geometric counterexample has increasing horizontal order 1,...,n-1.
    V=range(n)
    W=range(1,n)
    T3=tuple(combinations(V,3))
    signs={t:i+1 for i,t in enumerate(T3)}
    nv=len(T3)
    F=[]
    def var():
        nonlocal nv
        nv+=1;return nv
    def o(a,b,c):
        return (-1 if ((a>b)+(a>c)+(b>c))%2 else 1)*signs[tuple(sorted((a,b,c)))]
    for a,b in combinations(W,2):F.append((o(0,a,b),))
    patterns=tuple(z for z in product((-1,1),repeat=4)
        if sum(a!=b for a,b in zip(z,z[1:]))>1)
    for a,b,c,d in combinations(W,4):
        Q=(o(a,b,c),o(a,b,d),o(a,c,d),o(b,c,d))
        for t in patterns:F.append(tuple(-x*y for x,y in zip(Q,t)))
    def atmost(vals,lim):
        if len(vals)<=lim:return
        prev={}
        for x in vals[:-1]:
            cur={}
            for k in range(1,min(lim,len(prev)+1)+1):
                y=cur[k]=var()
                if k==1:F.append((-x,y))
                if k in prev:F.append((-prev[k],y))
                if k-1 in prev:F.append((-x,-prev[k-1],y))
            if lim in prev:F.append((-x,-prev[lim]))
            prev=cur
        F.append((-vals[-1],-prev[lim]))
    ins={}; e={}
    for a,b,c in T3:
        T=(a,b,c)
        candidates=range((b if a==0 else a)+1,c)
        E=e[T]=var()
        vals=[]
        s=o(a,b,c)
        for u in candidates:
            if u==b:continue
            if a==0:t=o(b,c,u)
            else:
                t=var()
                tt=(o(a,b,u),o(b,c,u),o(c,a,u))
                for q in tt:F.extend(((-t,-s,q),(-t,s,-q)))
                F.extend(((t,-s,*(-q for q in tt)),(t,s,*tt)))
            vals.append(t);ins[T,u]=t;F.append((-t,-E))
        F.append((*vals,E))
        atmost(vals,4)
        if anchor and a==0:
            for D in combinations(candidates,4):
                g=[-ins[T,u] for u in D]
                Q=(*T,*D)
                for row in LOCAL:F.append(tuple(g+[(1 if k>0 else -1)*
                    o(*(Q[j] for j in L3[abs(k)-1])) for k in row]))

    # Every convex hexagon with an empty alternating triangle yields a hole
    # by replacing the other three vertices with closest points in the ears.
    R={}; S={}
    for d in (1,-1):
        for a,b,c in combinations(W,3):
            R[d,a,b,c]=var()
            S[d,a,b,c]=var()
        for a,b,c,f in combinations(W,4):
            F.append((-d*o(a,b,c),-d*o(b,c,f),R[d,a,c,f]))
        for a,c,d0,e0 in combinations(W,4):
            F.append((-d*o(c,d0,e0),-R[d,a,c,d0],-e[a,c,e0],S[d,a,d0,e0]))
        for a,d0,e0,f in combinations(W,4):
            F.append((-S[d,a,d0,e0],-d*o(d0,e0,f)))
        for a,d0,e0 in combinations(W,3):
            for b in range(a+1,e0):
                F.append((-S[d,a,d0,e0],d*o(a,b,e0)))
    for a,r0,s0,f in combinations(W,4):
        F.append((-R[1,a,r0,f],-R[-1,a,s0,f],-e[a,r0,s0]))
        F.append((-R[-1,a,r0,f],-R[1,a,s0,f],-e[a,r0,s0]))

    # Hexagons containing the pivot. Their other five vertices form a cup.
    B={}; G={}
    for b,c in combinations(W,2):
        B[b,c]=var()
        G[b,c]=var()
    for a,b,c in combinations(W,3):
        F.append((-o(a,b,c),B[b,c]))
        F.append((-B[a,b],-o(a,b,c),-e[0,a,c],G[b,c]))
        F.append((-G[a,b],-o(a,b,c)))

    # An ordinary 6-cap lifts to a 7-fan with triangular hull.
    Cap={}
    for a,b in combinations(W,2):
        for r in range(3,6):
            Cap[a,b,r]=var()
    for a,b,c in combinations(W,3):
        F.append((o(a,b,c),Cap[b,c,3]))
        for r in range(3,5):
            F.append((-Cap[a,b,r],o(a,b,c),Cap[b,c,r+1]))
        F.append((-Cap[a,b,5],o(a,b,c)))
    return nv,F,signs,ins

def witness():
    P = (
        (0, 0, 1), (0, 1, 100001), (-4191, 1, 93930),
        (-8553, 1, 87472), (-14666, 1, 78288), (-20065, 1, 70079),
        (-27526, 1, 70329), (-35132, 1, 56051), (-39641, 1, 53183),
        (-46509, 1, 37052), (-51167, 1, 26025), (-58422, 1, 37004),
        (-65547, 1, 14161), (-71206, 1, 7326), (-77185, 1, 1),
        (-82442, 1, 200001), (-86724, 1, 175539), (-94713, 1, 130042),
        (-100000, 1, 100001),
    )
    V = tuple(range(len(P)))
    assert len(P) == 19 and all(w > 0 for _, _, w in P)
    
    
    def determinant(a, b, c):
        x, y, z = P[a]
        u, v, w = P[b]
        r, s, t = P[c]
        return x * (v*t - w*s) - y * (u*t - w*r) + z * (u*s - v*r)
    
    
    D = {}
    minimum = None
    triangles = list(combinations(V, 3))
    for a, b, c in triangles:
        d = determinant(a, b, c)
        assert d != 0, (a, b, c)
        minimum = abs(d) if minimum is None else min(minimum, abs(d))
        s = 1 if d > 0 else -1
        D[a, b, c] = D[b, c, a] = D[c, a, b] = s
        D[b, a, c] = D[a, c, b] = D[c, b, a] = -s
    
    
    
    assert minimum == 4191
    inside = {}
    for a, b, c in triangles:
        s = D[a, b, c]
        inside[a, b, c] = sum(
            1 << p for p in V if p not in (a, b, c)
            and D[a, b, p] == D[b, c, p] == D[c, a, p] == s
        )
    histogram = Counter(m.bit_count() for m in inside.values())
    assert histogram == {0:350, 1:298, 2:145, 3:76, 4:100}
    
    
    convex = 0
    for Q in combinations(V, 6):
        mask_q = sum(1 << p for p in Q)
        covered = 0
        for T in combinations(Q, 3):
            covered |= inside[T]
            if covered & mask_q:
                break
        else:
            convex += 1
            assert covered, ("empty convex hexagon", Q)
    
    
    
    assert convex == 1700
    cycles = correct_turns = simple = 0
    for T, mask in inside.items():
        if mask.bit_count() != 4:
            continue
        a, b, c = T
        interior = [p for p in V if mask >> p & 1]
        for path in permutations((b, c, *interior)):
            Q = (a, *path)
            cycles += 1
            if any(D[Q[i-1], p, Q[(i+1) % 7]] != (1 if p in T else -1)
                   for i, p in enumerate(Q)):
                continue
            correct_turns += 1
            edges = list(zip(Q, Q[1:] + Q[:1]))
            if any(D[u, v, x] != D[u, v, y] and D[x, y, u] != D[x, y, v]
                   for (u, v), (x, y) in combinations(edges, 2)
                   if len({u, v, x, y}) == 4):
                continue
            simple += 1
            raise AssertionError(("simple pseudo-triangle on seven vertices", Q))
    
    
    assert (cycles, correct_turns, simple) == (72000, 2025, 0)
    print("minimum absolute homogeneous determinant:", minimum)
    print("triangle occupancies:", [histogram[k] for k in range(5)])
    print("six-subsets, convex, empty convex:", comb(len(P), 6), convex, 0)
    print("cycles, correct turns, simple:", cycles, correct_turns, simple)
    

if __name__ == "__main__":
    assert len(sys.argv) in (2, 3)
    mode=sys.argv[1]
    if mode=="witness":witness()
    elif mode=="atlas":atlas()
    elif mode=="cnf":
        n=int(sys.argv[2]) if len(sys.argv)>2 else 20
        m,F,_,_=build(n,True)
        sys.stdout.write(f"p cnf {m} {len(F)}\n")
        sys.stdout.write("".join(" ".join(map(str,R))+" 0\n" for R in F))
    else:raise ValueError("unknown mode")

