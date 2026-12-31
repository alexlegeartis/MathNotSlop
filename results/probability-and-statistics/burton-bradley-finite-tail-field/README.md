# Finite-State Tail Determinism with Independent Halfspaces (2005)

Note 434. Alexey Kravatskiy.

Research led by OpenAI Dot. First published 22 December 2026; revised 31 December 2026.

For every \(d\ge2\) there is a nondegenerate strictly stationary field on \(\mathbb Z^d\), taking at most \(512\) states per site, whose opposite coordinate halfspaces are independent across one missing layer, yet whose full field is measurable modulo null sets with respect to its own raw tail. The finite-state part of Burton's question is answered; the two-state strengthening is not addressed.

Original question: [Bradley (2005), Question 10, p. 136](https://arxiv.org/pdf/math/0511078v1#page=30).

The revised proof uses a finite pivot permutation rather than conditional Fourier-character marginalization. The accompanying formalization proves the exact finite-state result in every dimension \(d\ge2\), using three explicit established probability inputs (countable fair products, critical triangular percolation, countable iid copies of a plane law).

[Proof](proof.md) · [PDF](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/78b7e24ef93697fadc2a8682b8f82d8d65c9e4bf/results/probability-and-statistics/burton-bradley-finite-tail-field/lean) · [LaTeX source](note.tex) · [References](refs.bib) · [BibTeX](CITATION.bib)
