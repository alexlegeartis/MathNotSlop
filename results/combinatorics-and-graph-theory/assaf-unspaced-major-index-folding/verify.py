from itertools import permutations
from collections import defaultdict
P = list(permutations(range(1,9)))
ix = {w:i for i,w in enumerate(P)}
def move(w,i,k):
    a,b,c = sorted(w.index(j) for j in (i-1,i,i+1))
    v = list(w)
    if w[b] == i: return w
    if c-a > k: v[a],v[c] = w[c],w[a]
    elif w[a] == i: v[a],v[b],v[c] = w[b],w[c],w[a]
    else: v[a],v[b],v[c] = w[c],w[a],w[b]
    return tuple(v)
def maj(w,k):
    return sum(i+1 for i in range(8-k) if w[i]>w[i+k])+sum(
        w[i]>w[j] for i in range(8)
        for j in range(i+1,min(8,i+k)))
def mask(w):
    return sum(1<<j for j in range(1,8)
               if w.index(j)>w.index(j+1))
def groups(k):
    par = list(range(len(P)))
    def find(a):
        while par[a]!=a:
            par[a] = par[par[a]]
            a = par[a]
        return a
    for a,w in enumerate(P):
        for i in range(2,8):
            v=move(w,i,k)
            assert move(v,i,k)==w and maj(v,k)==maj(w,k)
            par[find(a)]=find(ix[v])
    out=defaultdict(list)
    for a,w in enumerate(P): out[find(a)].append(w)
    return list(out.values())
C=next(B for B in groups(3) if tuple(map(int,'23718654')) in B)
assert (len(C),maj(C[0],3),sum(mask(w)==114 for w in C))==(599,16,7)
rows=[]
for B in sorted(groups(4),key=min):
    if maj(B[0],4)==16:
        rows.append((min(B),len(B),sum(mask(w)==114 for w in B)))
assert len(rows)==16
assert [(n,m) for _,n,m in rows if n>=599]==[(614,6)]
