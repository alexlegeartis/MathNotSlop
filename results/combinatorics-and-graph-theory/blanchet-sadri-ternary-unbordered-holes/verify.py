from itertools import combinations
for q in (5,6,7):
    L=8*q+13
    groups=[{0,1,2,L-2,L-1},{4*q+5,L-3,L},{6+4*j for j in range(q)}]
    assert sum(map(len,groups))==len(set.union(*groups))==q+8
    distances={abs(x-y) for A,B in combinations(groups,2) for x in A for y in B}
    assert distances==set(range(1,L+1))
    assert (q+7)**2//3<L
    print(L+1,L+1-q-8)
