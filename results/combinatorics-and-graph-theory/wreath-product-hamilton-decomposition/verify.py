#!/usr/bin/env python3
"""Exact examples for the two Latin constructions and the Hamilton lift."""
from math import gcd

def compose(p, q):
    return tuple(p[i] for i in q)

def inverse(p):
    out = [0]*len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)

def transposition(m, a, b):
    p = list(range(m))
    p[a], p[b] = b, a
    return tuple(p)

def cycle(m, seq):
    p = list(range(m))
    for a, b in zip(seq, seq[1:] + seq[:1]):
        p[a] = b
    return tuple(p)

def is_cycle(p, subset=None):
    selected = set(range(len(p)) if subset is None else subset)
    start = min(selected)
    seen, current = set(), start
    while current not in seen:
        seen.add(current)
        current = p[current]
    return current == start and seen == selected

def regular(rows):
    m = len(rows)
    s = set(range(m))
    return all(set(r)==s for r in rows) and all(set(col)==s for col in zip(*rows))

def match(left, right, allows):
    """Find a perfect matching by augmenting paths."""
    result = {}
    def augment(i, seen):
        for j in right:
            if j in seen or not allows(i,j):
                continue
            seen.add(j)
            if j not in result or augment(result[j], seen):
                result[j] = i
                return True
        return False
    for i in left:
        assert augment(i, set())
    return {i:j for j,i in result.items()}

def finish_rows(rows, m):
    while len(rows) < m:
        perm = match(range(m), range(m), lambda i,j: all(r[i]!=j for r in rows))
        rows.append(tuple(perm[i] for i in range(m)))
    assert regular(rows)
    return rows

def middle(m, c):
    # The columns chosen for the swap are 1 through c, excluding marker 0.
    pi = compose(cycle(m,list(range(1,c+1))),cycle(m,[0]+list(range(c+1,m))))
    square = [[None]*m for _ in range(m)]
    for i in range(m):
        assert pi[i] != i
        square[i][i] = 0
        square[i][pi[i]] = 1
    for symbol in range(2,m):
        Ma = match(range(m), range(m), lambda i,j: square[i][j] is None)
        for i,j in Ma.items():
            square[i][j]=symbol
    q = list(map(tuple,square))
    P = cycle(m,list(range(m)))
    T = transposition(m,0,1)
    p = [compose(inverse(q_i),P) for q_i in q]
    qp = [compose(T,r) if 1<=i<=c else r for i,r in enumerate(q)]
    return p,qp

def one(m):
    assert m>=6 and m%2==0
    base = {2:(1,3,4,5,0,2),0:(1,3,4,0,6,7,2,5)}
    K = base[m%4]
    while len(K)<m:
        u=len(K)
        K+= (u+2,u+3,u,u+1)
    B = cycle(m,list(range(1,m)))
    T = transposition(m,0,1)
    P = compose(T,B)
    assert K[0]==1 and K[1]!=0 and all(K[i]!=i for i in range(m))
    assert is_cycle(compose(K,B)) and is_cycle(compose(inverse(K),B))
    D = compose(T,compose(K,T))
    s = inverse(D)[1]
    M = match([i for i in range(m) if i not in (0,s)],list(range(2,m)),
              lambda i,j: i!=j and D[i]!=j)
    row=tuple(1 if i==0 else 0 if i==s else M[i] for i in range(m))
    q=finish_rows([tuple(range(m)),D,row],m)
    k=next(i for i in range(m) if i not in (0,1,s))
    rename=transposition(m,0,k)
    q=[compose(r,rename) for r in q]
    p=[compose(inverse(r),P) for r in q]
    qp=[compose(T,r) if i<3 else r for i,r in enumerate(q)]
    qp[0],qp[1]=qp[1],qp[0]
    return p,qp

def verify_pairs(p, q, c):
    assert regular(p) and regular(q)
    m=len(p)
    special=[]
    for i, (u,v) in enumerate(zip(p,q)):
        product=compose(v,u)
        if is_cycle(product):
            continue
        assert u[0] and v[0] and not product[0]
        assert is_cycle(product,range(1,m))
        h1=compose(transposition(m,0,u[0]),u)
        h2=compose(transposition(m,0,v[0]),v)
        assert compose(h2,h1)==product
        special.append(i)
    assert len(special)==c
    return special

def verify_lift(n,p,q,shifts):
    """Directly reconstruct all arcs when H uses these coprime cyclic shifts."""
    m=len(p)
    special=verify_pairs(p,q,len(shifts))
    rows=[[u,v]+[r for _ in range(n//2-1) for r in (u,inverse(u))]
          for u,v in zip(p,q)]
    expected={((j,x),((j+1)%n,y)) for j in range(n)
              for x in range(m) for y in range(m)}
    actual=set()
    renames=[]
    for j in range(n):
        rename={0:0}
        for i,k in zip(special,shifts):
            assert gcd(k,m)==1 and k not in rename
            rename[k]=rows[i][(j-1)%n][0]
        assert len(set(rename.values()))==len(rename)
        for a,b in zip([k for k in range(m) if k not in rename],
                       [k for k in range(m) if k not in rename.values()]):
            rename[a]=b
        renames.append(rename)
        for k in shifts:
            expected.update(((j,rename[a]),(j,rename[(a+k)%m])) for a in range(m))
    def own(arcs):
        assert len(arcs)==n*m and not(actual&arcs)
        succ=dict(arcs)
        assert len(succ)==n*m and len(set(succ.values()))==n*m
        x=(0,0)
        visited=set()
        while x not in visited:
            visited.add(x)
            x=succ[x]
        assert x==(0,0) and len(visited)==n*m
        actual.update(arcs)
    for i,r in enumerate(rows):
        cross={((j,x),((j+1)%n,r[j][x])) for j in range(n) for x in range(m)}
        if i not in special:
            own(cross)
            continue
        shift=shifts[special.index(i)]
        marked={((j,0),((j+1)%n,r[j][0])) for j in range(n)}
        local={((j,renames[j][a]),(j,renames[j][(a+shift)%m])) for j in range(n)
               for a in range(m)}
        removed={(u,v) for (u,v) in local if u[1]==0}
        own(marked | (local-removed))
        own((cross-marked) | removed)
    assert len(actual)==n*m*(m+len(shifts)) and actual==expected

if __name__=="__main__":
    interior=single=lifts=0
    for m in range(4,25):
        for c in range(2,m-1):
            verify_pairs(*middle(m,c),c)
            interior+=1
        if m>=6 and m%2==0:
            p,q=one(m)
            verify_pairs(p,q,1)
            single+=1
            for n in (2,4,6):
                verify_lift(n,p,q,[1])
                lifts+=1
    for m,shifts in [(5,[1,2]),(7,[1,2,4]),(8,[1,3,5]),(10,[1,3,7]),(14,[1,3,5,9,11])]:
        for n in (2,4,6):
            verify_lift(n,*middle(m,len(shifts)),shifts)
            lifts+=1
    print(f"Checked {interior} interior pairs-of-Latin-squares cases, "
          f"{single} single-row cases and {lifts} complete Hamilton decompositions.")

