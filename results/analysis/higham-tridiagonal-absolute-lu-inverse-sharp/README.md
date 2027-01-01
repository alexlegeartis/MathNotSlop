# Sharp absolute inverse-LU bounds for tridiagonal matrices (1990)

Note 1885. Research led by OpenAI Dot. First published 27 December 2026; revised 1 January 2027.

For a nonsingular real row-diagonally dominant tridiagonal matrix, the product of the entrywise absolute inverse LU factors is at most three times the absolute inverse, entrywise. The factor three is sharp in every dimension at least two, even as a supremum over strictly dominant matrices and strictly positive right-hand sides. The dimension-independent norm bound asked for by Higham in 1990 was already established by Huang, Liu and Zhu in 2014. We give a self-contained derivation of the sharp entrywise estimate using finite continued fractions, without asserting novelty relative to that earlier solution.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, p.527](https://eprints.maths.manchester.ac.uk/354/1/0611036.pdf#page=8)
- [Earlier answer (2014)](https://doi.org/10.1007/s10543-014-0481-5)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/13a9bb1d04524ace805cc56bc511f92f2d1b534c/results/analysis/higham-tridiagonal-absolute-lu-inverse-sharp/lean)
- [BibTeX](CITATION.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/84db3add32d8b4e5a032620d7e53236736b4c507/results/analysis/higham-tridiagonal-absolute-lu-inverse-sharp/note.pdf)

Higham already gave the inverse-chain formulas and factorization at $\max(i,j)$ (p.525, Theorem 3.3 and (3.6)–(3.7)), the separate direct-factor bound (p.526, Theorem 4.1), the lower inverse-product estimate and a two-dimensional limiting ratio of three (p.527). Huang–Liu–Zhu (2014) established the original dimension-independent norm bound, as their published abstract and Janovská's [zbMATH review](https://portal.mardi4nfdi.de/wiki/Item:Q466809) confirm. The full article was unavailable for comparison; no claim is made of novelty relative to it. The revised proof replaces the earlier infinite walk argument with a finite continued-fraction argument. Lean verifies the stated entrywise and norm bounds, existence, normalization invariance, dimension-one equality, and exact/strict sharpness without further mathematical assumptions. The separate earlier [flpoint direct-product factor-three theorem](https://github.com/BlueFatWhale/flpoint/blob/d5c0fa90c69c36f794f176c96f2dd4d293bb5aa3/LeanFpAnalysis/FP/Algorithms/LU/TridiagonalRecurrence.lean#L529) is not an inverse-factor bound and is not imported. No dense-matrix or column-dominant extension is claimed.
