from itertools import combinations, product
from collections import defaultdict, Counter

E = set()
def edge(a,b):
    E.add(tuple(sorted((a,b))))
for i in range(5):
    edge(0,1+i); edge(11,6+i)
    edge(1+i,1+(i+1)%5); edge(6+i,6+(i+1)%5)
    edge(1+i,6+i); edge(1+i,6+(i-1)%5)
def adj(a,b): return tuple(sorted((a,b))) in E
V = set(range(12)); outer = {0,1,2}
F = [t for t in combinations(sorted(V),3)
     if all(adj(a,b) for a,b in combinations(t,2)) and set(t)!=outer]
EI = {e:i+12 for i,e in enumerate(sorted(E))}
assert len(E)==30 and len(F)==19
outs = outer | {EI[e] for e in E if set(e)<=outer}
D = defaultdict(list)
outertypes = ((1,-1,-1),(-1,1,-1),(-1,-1,1),
              (0,1,-1),(1,0,-1),(1,-1,0))
for s in product((-1,0,1), repeat=9):
    for os in outertypes:
        t = os+s
        Z = {i for i in V if t[i]==0}
        es = [e for e in E if t[e[0]]==t[e[1]]==0]
        if not es: continue
        if any(all(t[i]==0 for i in f) for f in F): continue
        g = defaultdict(set)
        for a,b in es:
            g[a].add(b); g[b].add(a)
        for f in F:
            z = [i for i in f if not t[i]]
            if len(z)>=2: continue
            cross = [EI[tuple(sorted((a,b)))] for a,b in combinations(f,2)
                     if t[a]*t[b]==-1]
            pts = z+cross
            if len(pts)==2:
                a,b=pts; g[a].add(b); g[b].add(a)
        if any(i not in g for i in Z): continue
        ends = [i for i,d in g.items() if len(d)==1]
        if len(ends)!=2 or any(len(d)>2 for d in g.values()): continue
        if set(ends)-outs: continue
        order=[]; prev=None; u=min(ends)
        while u is not None:
            order.append(u); ns=g[u]-{prev}
            prev,u=u,next(iter(ns)) if ns else None
        if len(order)!=len(g): continue
        order=tuple(i for i in order if i<12)
        ST=tuple(sorted({a for e in es for a in e}))
        zm=sum(1<<i for i in Z)
        D[ST].append((t,order,zm))
C=sorted(D); Cs=[set(s) for s in C]
def monot(ts,order):
    seq=[ts[a] for a in order]
    return seq==sorted(seq) or seq==sorted(seq,reverse=True)
def compatible(i,j):
    for t,o,m in D[C[i]]:
        for t2,o2,m2 in D[C[j]]:
            if (m&m2).bit_count()>1: continue
            if monot(t,o2) and monot(t2,o): return True
    return False
A=[(1<<len(C))-1 for s in C]
nconf=0
for i in range(len(C)):
    for j in range(i):
        if len(Cs[i]&Cs[j])>1 or not compatible(i,j):
            A[i]^=1<<j; A[j]^=1<<i; nconf+=1
for i in range(len(C)): A[i]^=1<<i
ed=sorted(e for e in E if not set(e)<=outer)
Ems=[sum(1<<j for j,(a,b) in enumerate(ed) if a in S and b in S) for S in Cs]
Cands=[sum(1<<i for i,m in enumerate(Ems) if m>>j&1) for j in range(len(ed))]
pencilmask=sum(1<<j for j,e in enumerate(ed) if set(e)&outer)
assert max(m.bit_count() for m in Ems)<=5
assert all((m&pencilmask).bit_count()<=1 for m in Ems)
sizes=[sum(1<<i for i,m in enumerate(Ems) if m.bit_count()==k) for k in range(6)]
calls=Counter()
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m^=b
def rec(U,B,k):
    calls['calls']+=1
    if U==0:return ()
    if k==0 or (U&pencilmask).bit_count()>k or U.bit_count()>5*k:return
    cap=0;l=k
    for q in (5,4,3,2,1):
        a=min(l,(B&sizes[q]).bit_count());cap+=a*q;l-=a
    if U.bit_count()>cap:return
    avail=None
    for e in bits(U):
        bb=B&Cands[e]
        if not bb:return
        if avail is None or bb.bit_count()<avail.bit_count():avail=bb
        if avail.bit_count()==1:break
    for i in bits(avail):
        r=rec(U^Ems[i],B&A[i],k-1)
        if r is not None:return (i,)+r
    return
assert len(C)==318 and sum(map(len,D.values()))==5616 and nconf==25878
assert (len(ed),pencilmask.bit_count())==(27,9)
r=rec((1<<len(ed))-1,(1<<len(C))-1,11)
assert r is None
print('PASS: support sets',len(C),'variants',sum(map(len,D.values())),
      'incompatible pairs',nconf,'recursive calls',calls['calls'])
