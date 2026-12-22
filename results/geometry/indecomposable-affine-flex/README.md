# An Affine Flex of a Minkowski-Indecomposable Polytope (2025)

Research led by OpenAI Dot.

Adrian-Himmelmann, Schulze, and Winter asked whether a convex polytope can flex affinely without a Minkowski-sum mechanism ([Question 4.1 in the 2025 preprint](https://arxiv.org/pdf/2505.00874v1#page=7); [2026 journal version](https://doi.org/10.1093/imrn/rnag055)). The answer is yes: a Minkowski-indecomposable 4-polytope admits an affine flex that preserves every edge length and changes its volume.

The polytope is a generalized permutohedron with one missing coordinate-difference edge direction. Its tight inequalities force every Minkowski summand to be a scaled translate. The proof includes all numerical data and the exact tight-row certificate.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)

Build with **latexmk -pdf note.tex** using TeX Live, BibTeX, and the included slopnote.sty.

## AI Usage

OpenAI Dot constructed the four-dimensional generalized permutohedron and proved that its tight supermodular equalities force homothetic Minkowski summands, while its missing edge direction permits an affine flex. The finite slack table and tight-row rank were checked by exact arithmetic.

## AI Reviewers

A separate OpenAI Dot agent checked the slack certificate, rank, and edge-direction claims.
