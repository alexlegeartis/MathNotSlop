
# Supplementary reproducibility details

The following material was moved unchanged from the scientific proof; it preserves the computational checks.

```python
F = 1383
T = [True] + [False] * F
for n in range(1, F+1):
    T[n] = any(n >= g and T[n-g]
               for g in (77,80,140,245))
assert not T[F]
assert all(T[n] != T[F-n] for n in range(F+1))
def minimal(T):
    G = []
    for n in range(1, F+1):
        if T[n] and not any(n >= g and T[n-g] for g in G):
            G.append(n)
    return G
gaps = []
for i in range(18):
    gaps.append(sum(not a for a in T))
    if i == 17:
        break
    G = minimal(T)
    T = [all(n+g > F or T[n+g] for g in G)
         for n in range(F+1)]
assert gaps == [692,691,687,678,662,639,609,572,528,
                479,426,396,348,289,222,180,132,61]
assert T[49]
```


