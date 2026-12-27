
# Supplementary reproducibility details

The following material was moved unchanged from the scientific proof; it preserves the computational checks.

```python
def g2(n):
    d = [i for i in range(1, n+1) if n%i == 0]
    s = set(d) | {a+b for i,a in enumerate(d) for b in d[i+1:]}
    return next(i for i in range(1,2*n+1) if i not in s)
assert g2(360)==59 and g2(420)==53
```


