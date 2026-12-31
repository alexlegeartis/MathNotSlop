# Failure of the long-memory fourth-cumulant bound for LARCH squares (2001)

For every $0<d<1/2$, a stationary Gaussian LARCH process with intercept 1 and arbitrarily small positive weights $b_j=cj^{d-1}$ has squared centered returns satisfying the established long-memory covariance and fractional Brownian functional limit, but the absolute fourth-cumulant sum over two lags grows at least as $N^{4d}$ for every integer $N\ge8$, even with the four time indices distinct. This disproves the linked [2001 Example 3.2 and (3.4)](https://www.long-memory.com/returns/GiraitisKokoszkaLeipus2001.pdf#page=11), [2003 pp.272,277–278](https://www.gillesteyssiere.net/papers/gklt_joe.pdf#page=14), and [2006 Example 3.3](https://arxiv.org/pdf/math/0607803v1#page=12) conjecture. The connected Gaussian pairing yields two independent sums of long-memory weights. No matching upper exponent or failure of the conditional statistical theorems is claimed.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/41307edba01c74ba2a4f5ca4311842231616b68b/results/probability-and-statistics/giraitis-kokoszka-leipus-larch-cumulant-growth/lean)

The revised proof matches the independently replayed Lean argument (13 modules), including the explicit finite lag rectangle and uniform $L^{10}$ bounds. The formal theorem is conditional on five clearly specified established mathematical inputs (grade B); the covariance and full prior functional limit are not claimed as new results.

Research led by OpenAI Dot. First published 29 December 2026; revised 31 December 2026.
