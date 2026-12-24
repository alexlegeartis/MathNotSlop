from itertools import combinations
from fractions import Fraction as F
from collections import Counter
V='ABCDabcdpqr'
faces='ABa BCb CDc DAd aBb bCc cDd dAa abp bcp cdq dar pcq qdr rap pqr'.split()
edges=Counter(tuple(sorted((f[i],f[(i+1)%3]))) for f in faces for i in range(3))
assert len(edges)==26
assert set(e for e,k in edges.items() if k==1)=={('A','B'),('B','C'),('C','D'),('A','D')}
assert set(edges.values()) <= {1,2}
adj={u:set() for u in V}
for u,v in edges:
    adj[u].add(v);adj[v].add(u)
for k in range(4):
    for S in combinations(V,k):
        rem=set(V)-set(S); seen={next(iter(rem))}
        while True:
            nxt=seen | (set().union(*(adj[u] for u in seen)) & rem)
            if nxt==seen: break
            seen=nxt
        assert seen==rem
D=dict(zip(V,[(0,0),(1,0),(1,1),(0,1),
    (F(1,2),F(1,4)),(F(3,4),F(1,2)),(F(1,2),F(3,4)),(F(1,4),F(1,2)),
    (F(5,8),F(1,2)),(F(13,32),F(17,32)),(F(15,32),F(13,32))]))
def twoarea(f):
    (x,y),(u,v),(w,z)=map(D.get,f)
    return (u-x)*(z-y)-(v-y)*(w-x)
areas=list(map(twoarea,faces))
assert areas==[F(1,4)]*4+[F(3,16)]*4+[F(1,32)]*4+[F(13,256),F(11,512),F(7,256),F(13,512)]
assert min(areas)>0 and sum(areas)==2
assert F(7,12)**2-F(5,16)==F(1,36)
print("11 vertices, 16 positive triangular faces, 26 edges, 4-connectivity verified.")
