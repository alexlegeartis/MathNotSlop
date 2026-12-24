from itertools import product,combinations
P=dict(a=(0,1,1),b=(1,0,1),c=(1,2,2),d=(2,0,1),e=(2,2,0),f=(3,1,1),p=(1,1,1),q=(2,1,1))
def maxcells(vertices):
    cells=set()
    for o in product(range(-1,4),repeat=3):
        c=frozenset(k for k in vertices if all(o[j]<=P[k][j]<=o[j]+1 for j in range(3)))
        if c:cells.add(c)
    return {c for c in cells if not any(c<b for b in cells)}
def complex(vertices):
    facets=maxcells(vertices)
    sq=frozenset('bdpq')
    if sq in facets:facets.remove(sq);facets|={frozenset('bdp'),frozenset('dpq')}
    return set(frozenset(x) for f in facets for i in range(1,len(f)+1) for x in combinations(f,i))
def fmt(cells):return sorted(''.join(sorted(x)) for x in cells)
for v,expected in [('abcdefpq',[8,15,8,0]),('abcdefp',[7,10,3,0]),('abcdefq',[7,10,3,0]),('abcdef',[6,5,0,0])]:
    K=complex(v);counts=[sum(len(c)==j for c in K) for j in [1,2,3,4]];assert counts==expected
    print(v,fmt(maxcells(v)),counts)
K=complex('abcdefpq')
seq=[('cq','cpq'),('ep','epq'),('eq','efq'),('fq','dfq'),('dq','dpq'),('dp','bdp'),('cp','acp'),('bp','abp'),('q','pq'),('p','ap')]
for a,b in seq:
    a,b=frozenset(a),frozenset(b);assert a<b and len(b)==len(a)+1
    assert {v for v in K if a<v}=={b}
    K-={a,b}
assert K==complex('abcdef')
print('all cells, collapses and Euler characteristics verified')
