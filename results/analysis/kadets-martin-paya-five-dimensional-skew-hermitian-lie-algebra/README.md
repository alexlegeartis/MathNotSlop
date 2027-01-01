# Dimensions of skew-Hermitian Lie algebras in five-dimensional real Banach spaces (2006)

Note 2205. First published 28 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

The possible dimensions of the zero-numerical-radius space of a five-dimensional real Banach space are exactly 0,1,2,3,4,6,10. This answers Problem 28 of Kadets, Martín and Payá (2006), not general-dimensional Problem 27 or a classification of Banach isometry types. An elementary maximal-bracket and Jacobi argument gives a commuting triple in any five-dimensional Lie algebra with positive definite invariant inner product and rules out dimension five using the classical rotation-block normal form. The other exclusions and realizations build on earlier results. The classical compact Lie-group rank-one classification also gives the obstruction; this is an alternative argument, not a new structural theorem.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [KMP 2006 Problem 28, p.170](https://rac.es/ficheros/doc/00233.pdf#page=16) · [arXiv v1](https://arxiv.org/pdf/math/0605781v1#page=16) · [Martín 2009 Problem 1.3.7, p.20](https://www.ncmath.org/sites/default/files/2009-34-atmw-lecturenotes2.pdf#page=20)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/006d84dc8f607415f7378824616d237c7fe4cc8d/results/analysis/kadets-martin-paya-five-dimensional-skew-hermitian-lie-algebra/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a02170053ceb8c12276a5879b716598ae3eb0a95/results/analysis/kadets-martin-paya-five-dimensional-skew-hermitian-lie-algebra/note.pdf)

16 independently replayed modules, grade B because five established results remain explicit theorem inputs: Auerbach reduction, Rosenthal strict dimension gap (both as stated in KMP, original book/chapter unavailable), simultaneous real rotation normal form, one-way ℓ1 diagonal decomposition, Euclidean skew-adjoint identification. The commuting triple, rank bound, diagonal norming-pair converse, dimensions and witnesses are proved internally. No firstness, new historical count or claim that the original compact group argument is the Lean proof.
