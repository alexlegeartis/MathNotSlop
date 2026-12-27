
# Supplementary reproducibility details

The following material was moved unchanged from the scientific proof; it preserves the computational checks.

Exact inline check in original Markdown:
```python
from math import comb,factorial
assert 2*(comb(115,23)+comb(115,46))<2**109
assert factorial(115)>5**109*factorial(23)**5
```

