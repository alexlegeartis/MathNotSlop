# A positive semigroup with a one-dimensional sun-dual quotient (1992)

Note 2232. Alexey Kravatskiy; research led by OpenAI Dot. First published 29 December 2026; revised 1 January 2027.

A positive, constant-preserving strongly continuous contraction semigroup on $c=C(\mathbb N\cup\{\infty\})$ has sun-dual exactly the functionals assigning zero mass to infinity. The quotient is nonzero and isometric to the scalar field. The revised deterministic positive averaging mechanism is related to van Neerven's nonpositive summing semigroup modulo constants, with an extra $e^{-t}$ factor; it replaces the previous Kingman pure-death process argument.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Original question, dissertation Open Problem (3), p.119 (PDF126)](https://ir.cwi.nl/pub/29008/Thesis_J_van_Neerven.pdf#page=126)
- [Lean sources](lean/) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9b7cac6252c86af0105ffc1fbb7f54dcdccc59df/results/analysis/van-neerven-positive-semigroup-sun-dual-quotient/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/8103b36d90d412d71788a64fe368a7bff6e4ac4f/results/analysis/van-neerven-positive-semigroup-sun-dual-quotient/note.pdf)

The exact deterministic proof is Lean-verified without additional theorem premises. It covers the actual real Banach lattice, the complex companion, the canonical dual atomic norm, the sun-dual quotient, positive-time adjoint continuity and the failure of sigma-Dedekind completeness. No claim is made that the earlier Kingman-based stochastic argument was formally verified or that the result has historical firstness. The 1994 Corollary 2.2 has two hypotheses; our lattice fails sigma-Dedekind completeness although its dual norm is order-continuous. See the exact source and proof correspondence in Reproduction.
