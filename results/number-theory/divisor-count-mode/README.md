# The mode of the divisor-count function (2019)

Note 1645. For all sufficiently large integers $x$, every mode of the divisor-count function on $1,\ldots,x$ is a power of two, with exponent given by rounding $\log\log x+c$ down outside a vanishing uncertainty window. The explicit constant $C>1/2$ gives maximal frequency asymptotic $Cx/\sqrt{2\pi\log\log x}$. The normalized modal value does not admit a single constant limit. This answers the refined asymptotic question of MathOverflow user514014, beyond the previously established divergence.

- [Complete note (PDF)](note.pdf)
- [Matched proof](proof.md)
- [Bibliography](refs.bib)
- [Original question](https://mathoverflow.net/questions/342473/)
- [Earlier divergence formalization](https://github.com/lefttosolve2/open-math-agents/blob/8fdeed13c18ff8917a8e133814a844100a15e721/proofs/mo-342473.lean#L656)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/number-theory/divisor-count-mode/note.pdf)
- [Lean formalization (Grade B) and reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/742019934402d0e765108f0469b600b0a7898cfa/results/number-theory/divisor-count-mode/lean)

First published 26 December 2026; revised 1 January 2027. The matched proof retains the classical Selberg–Delange input, credits Selberg's prior generic extraction and first-order estimate, and refines the central coefficient expansion by exact finite Taylor convolution and Bonferroni bounds to compare adjacent classes. It makes no claim to determine the exact choice of mode within the exceptional near-integer windows or to certify numerical approximations.

The Lean package retains the original [Mathlib copyright notices and license](lean/README.md#upstream-code-attribution) for its adapted Cauchy and entire Taylor-series lemmas.
