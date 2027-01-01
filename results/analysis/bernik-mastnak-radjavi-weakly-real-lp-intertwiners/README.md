# Weakly real semigroups without real intertwiners on $L^p$ (2007)

Note 2438. First published 30 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

For every finite $1\le p<\infty$, $p\ne2$, there is an irreducible weakly real semigroup of operators of rank at most one with real spectra on $L^p([0,1],\mathbb C)$, admitting no bounded complex-linear injective intertwiner with a real collection, even without requiring dense range. The closed weak real form is isomorphic over $\mathbb R$ to $\ell^p$; every nonzero separating invariant real subspace is its nonzero scalar multiple. Thus both forward formulations of Bernik–Mastnak–Radjavi Proposition 2.7(2) fail on these $L^p$ spaces, answering their Question 2.8 negatively. No separate decision of part (1) or case $p=\infty$ is asserted.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Original manuscript (2007), Question 2.8, p. 5](https://cs.smu.ca/~mmastnak/papers/realsemi.pdf#page=5) · [Journal publication (2008)](https://doi.org/10.1016/j.jmaa.2008.08.002)
- [Lean sources](lean/) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/4dd7e1bab96aaf1a405928920e6617cf235cd3ac/results/analysis/bernik-mastnak-radjavi-weakly-real-lp-intertwiners/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/7afca1ab8fbf6dea4fd1c8109904be37afda65c9/results/analysis/bernik-mastnak-radjavi-weakly-real-lp-intertwiners/note.pdf)

The revised proof reuses the known BMR rank-one mechanism and employs a weak real form of the wrong real Banach-space type. The Lean formalization verifies the actual model and all conclusions given four explicit established Banach-space results: the disjoint complemented-sequence theorem, the Ovsepian–Pełczyński biorthogonal-system theorem, the Rademacher embedding, and total incomparability of the sequence spaces. Those four theorems are not re-proved in Lean. The former Haar/block proof is not asserted to have been Lean-verified.
