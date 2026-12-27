
# Supplementary reproducibility details

The following material was moved unchanged from the scientific proof; it preserves the computational checks.

```python
from itertools import combinations, permutations
from math import prod
E = [
    (5,3,0,1,6), (1,5,3,0,6), (4,2,4,1,6),
    (0,5,3,1,6), (3,1,5,0,6), (2,4,1,4,6),
    (2,1,5,2,6), (2,2,1,5,6), (4,3,3,2,6),
    (1,4,4,2,6), (2,3,4,3,6), (1,2,2,5,6)
]
R = [[2**a for a in e[:4]] + [1] for e in E]
P = [
    (p, (-1)**sum(p[i] > p[j] for i in range(5) for j in range(i+1,5)))
    for p in permutations(range(5))
]
D = [
    sum(s*prod(R[c[i]][p[i]] for i in range(5)) for p,s in P)
    for c in combinations(range(12),5)
]
assert len(D) == 792
assert min(map(abs,D)) == 4 and max(map(abs,D)) == 164020
assert sum(d>0 for d in D) == 402 and sum(d<0 for d in D) == 390
assert prod(d%239 for d in D)%239 == 236
```


