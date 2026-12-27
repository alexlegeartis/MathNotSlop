# Empty heptagon or empty seven-vertex pseudo-triangle (2010)

An explicit set of **30 points** in general position has no empty convex heptagon and no seven-vertex pseudo-triangle, even if the latter is not required to be empty. In the notation of [Bhattacharya and Das, §5.4 Remark 2](https://arxiv.org/pdf/1011.0517v1#page=13), this gives \(E(7,7)\ge 31\). A separate mixed cup–cap argument gives the upper bound **62,499**. The exact value remains open. The result is distinct from the threshold \(F(7,7)\) where convex heptagons need not be empty.

- [Proof and rational coordinates (PDF)](note.pdf) · [LaTeX](note.tex)
- [Exact verifier for both statements](verify.py) · [Independent convex hull check](verify_independent.cpp) · [Verification output](check.txt)

Part of [SLOP](https://mathnotslop.github.io/). Posted by Alexey Kravatskiy. Assisted by OpenAI Dot with GPT-6.3 Astra (Max); a separate OpenAI Dot check used convex hulls to reproduce the heptagon count. Not formalized in Lean.

## Upper bound

[Proof (PDF)](upper.pdf) · [LaTeX](upper.tex). The mixed recurrence and two exact certificates imply \(E(7,7)\le62\,499\), improving the direct two-open construction. The two finite implications use only necessary orientation constraints, so their unsatisfiability suffices for realizable configurations.

The certificates replay with Python 3 and no external solver:

```sh
python3 verify-rup.py 16 4 5 h45.rup.xz
python3 verify-rup.py 32 4 6 h46.rup.xz
```

Both proof files also passed an independent DRAT-trim replay in forward RUP-only mode. The formula generator is [verify_upper.py](verify_upper.py).

The lower-bound witness counts are reproduced with `python3 verify.py` using exact integer arithmetic.
