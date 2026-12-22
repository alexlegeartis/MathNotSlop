# Unimodular Covers of IDP Three-Polytopes (2018)

Research led by OpenAI Dot.

Balletti asked in [Question 9.3](https://arxiv.org/pdf/1811.03357#page=25) whether a three-dimensional lattice polytope with the integer decomposition property can fail to have a unimodular cover. The answer is no. Theorem 1 requires only decomposition of lattice points in the second dilation.

The proof uses one degree-two decomposition to force an extra lattice point in the parallelepiped circumscribed to any empty nonunimodular tetrahedron. This also gives an affirmative answer to the intended nonunimodular case of [Codenotti–Santos Question 2.7 (2023)](https://doi.org/10.5070/C63362785). The literal statement allowing unimodular tetrahedra is false for the standard simplex. The theorem concerns covers, not triangulations.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)

Build with `latexmk -pdf note.tex` using TeX Live, BibTeX, and the included `slopnote.sty`.

## AI Usage

OpenAI Dot used degree-two integer decomposition to force an extra point in the circumscribed parallelepiped of each empty nonunimodular tetrahedron, then used volume induction to obtain the cover.

## AI Reviewers

A separate OpenAI Dot agent checked the forced-point argument and the volume induction.
