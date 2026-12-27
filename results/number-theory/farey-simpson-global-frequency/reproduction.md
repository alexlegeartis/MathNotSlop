
# Supplementary reproducibility details

The following material was moved unchanged from the scientific proof; it preserves the computational checks.

```python
from fractions import Fraction
from itertools import combinations
from math import gcd, comb
for n in (10, 20, 30):
    F = sorted(Fraction(a,b) for b in range(1,n+1)
               for a in range(b+1) if gcd(a,b)==1)
    count=0
    for x0,x1,x2,x3 in combinations(F,4):
        a=x0.numerator+x2.numerator
        b=x0.denominator+x2.denominator
        c=x1.numerator+x3.numerator
        d=x1.denominator+x3.denominator
        count += 2*(a*d > b*c)
    print(n,count,comb(len(F),2)**2)
```


