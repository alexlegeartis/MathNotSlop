
# Supplementary reproducibility details

The following material was moved unchanged from the scientific proof; it preserves the computational checks.

```python
from math import comb,factorial
from functools import lru_cache
@lru_cache(None)
def E(n):
    if n<=1: return (1,)
    p=E(n-1)
    return tuple((j+1)*(p[j] if j<len(p) else 0)+(n-j)*(p[j-1] if j else 0) for j in range(n))
def C(n,a,d,L):
    m=sum(L); p=[1]; div=1
    for t in L:
        z=E(t); q=[0]*(len(p)+len(z)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(z): q[i+j]+=x*y
        p=q; div*=factorial(t)
    return factorial(m)//div*sum(x*(comb(n+a-1-d-j,n) if d+j<a else 0) for j,x in enumerate(p))
assert [C(10,4,1,L) for L in [(4,5),(3,5),(4,4)]]==[105336,31752,31570]
```


