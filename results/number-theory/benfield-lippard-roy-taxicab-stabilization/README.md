# Eventual stabilization of exact-multiplicity taxicab numbers (2024)

Note 2163. Alexey Kravatskiy.

Research led by OpenAI Dot. First published 28 December 2026; revised 31 December 2026.

[Benfield, Lippard and Roy's 2024 Conjecture 1.6](https://arxiv.org/pdf/2404.08190v1#page=3), renumbered [Conjecture 1.7 in the journal version](https://d-nb.info/1363060198/34#page=3), was already resolved for arbitrary exponents in [the manuscript archived by CCCAUCHY, revision dated 13 December 2026](https://github.com/CCCAUCHY/taxicab-stability/blob/2e892054c8f611b984a2bd805d9374dec0511d7c/papers/repetition/taxicab-stability.pdf). This note gives a short, different proof using the classical positive fixed-length Waring theorem and the equal-sum block identity \(4^k-1=(2^k+1)(2^k-1)\). For every fixed \(k,m\ge2\), the multiplicity-\(m\) fiber is eventually the translate of a finite set (possibly empty).

The six-module Lean proof verifies that conclusion from the known positive fixed-length Waring theorem as an explicit input. The [earlier arbitrary-exponent Lean proof](https://github.com/CCCAUCHY/taxicab-stability/blob/2e892054c8f611b984a2bd805d9374dec0511d7c/repetition/lean/PowerTaxicab/Waring.lean) and [earlier square-case formalization](https://github.com/lefttosolve2/open-math-agents/blob/54cae718b4814be10513960ec0d3676fba1ba7cf/proofs/oeis-a374486.lean) both receive explicit credit. Neither a new historical solution nor a first formalization is claimed.

[Proof](proof.md) · [PDF](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/04067772d09c66a0db49790e8a6b8edd318d8a33/results/number-theory/benfield-lippard-roy-taxicab-stabilization/lean) · [LaTeX source](note.tex) · [References](refs.bib)
