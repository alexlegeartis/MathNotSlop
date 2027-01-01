# Cartesian powers of truncated multiset lattices need not be Macaulay (2001)

Note 1182. First published 24 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

For $P(n,k)=[0,k]^n$ with its all-positive vectors removed, no positive Cartesian power is Macaulay when $2\le k\le n-2$. When $k=n-1\ge2$, all powers of exponent at least two also fail. An immediate-shadow singleton minimizer cannot minimize its top-rank shadow. Already $P(4,2)$ itself disproves Leck's universal affirmative multiset extension. This refutation is not a classification of all fixed parameters. The ordinary Boolean case and the two-legged spider case are unaffected.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Original 2001 Rostock preprint Problem 10, p. 11](https://www.math.uni-rostock.de/math/pub/preprints/preprint/2001/pre01_06.pdf#page=11) · [2003 journal publication](https://doi.org/10.1016/S0012-365X(03)00234-6)
- [Lean sources](lean/) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/be30162da1b3c23b8c6ae250124e71e7a3cd82a5/results/combinatorics-and-graph-theory/leck-truncated-multiset-macaulay-powers/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/2083e8943db20a1e3b879c413a84ec98174e5659/results/combinatorics-and-graph-theory/leck-truncated-multiset-macaulay-powers/note.pdf)

The formalization checks the actual finite posets, rank and cover semantics, the general Macaulay order condition, both incompatible minimizers and both negative families including the explicit $P(4,2)$ witness; no external mathematical premises. The known positive cases and earlier general Macaulay duality are credited, not used as external Lean inputs.
