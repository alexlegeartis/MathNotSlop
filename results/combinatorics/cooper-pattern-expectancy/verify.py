from collections import Counter
from itertools import combinations, permutations
from math import comb

def patterns(p,k):
    return [tuple(1+sum(y<x for y in z) for x in z)
            for z in combinations(p,k)]

def table(n, word):
    tau = tuple(map(int,word))
    patterns3 = list(permutations(range(1,4)))
    out = Counter()
    size = 0
    for p in permutations(range(1,n+1)):
        if tau not in patterns(p,len(tau)):
            out.update(patterns(p,3))
            size += 1
    v = tuple(out[s] for s in patterns3)
    assert sum(v) == size*comb(n,3)
    return size,v

assert table(6,'12543') == (694,(2266,2178,2358,2363,2363,2352))
assert table(7,'12543') == (4582,(25671,23998,27513,27695,27695,27798))
assert table(7,'1432') == (2761,(17159,9405,18426,17433,17433,16779))
assert table(8,'1432') == (15767,(154888,78320,171556,159570,159570,159048))

def atlas(N, ceiling):
    keys = {k:list(permutations(range(1,k+1))) for k in range(2,ceiling+1)}
    maps = {}
    for tau in (t for bucket in keys.values() for t in bucket):
        for k in keys:
            maps[tau,k] = Counter()
    for p in permutations(range(1,N+1)):
        data = {k:Counter(patterns(p,k)) for k in keys}
        for m,ts in keys.items():
            for tau in ts:
                if tau not in data[m]:
                    for k in keys:
                        maps[tau,k].update(data[k])
    return maps,keys
for n in range(2,6):
    a,keys = atlas(n,n)
    b,_ = atlas(n+1,n)
    for (tau,k),x in a.items():
        y = b[tau,k]
        for s in keys[k]:
            for t in keys[k]:
                assert x[s] <= x[t] or y[s] > y[t]
