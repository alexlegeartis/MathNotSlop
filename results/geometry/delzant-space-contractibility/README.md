# The Space of Delzant Polytopes Is Contractible (2023)

Research led by OpenAI Dot.

Pelayo and Santos asked whether the space of Delzant polytopes has trivial fundamental group ([2023 preprint, Question 3.48](https://arxiv.org/pdf/2303.02369v1#page=31); [2025 journal version, Question 3.46](https://doi.org/10.1016/j.aim.2025.110624)). It is contractible in every dimension, for either the Hausdorff or the symmetric-difference-volume topology. The theorem concerns the polytopes themselves, not their quotient by integral-affine transformations.

A locally finite partition of unity and barycentric subdivision produce a continuous, uniformly controlled approximation by Delzant polytopes. Normal fans form a refinement chain on each interpolation simplex, so the largest positive term keeps the interpolation Delzant.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)

Build with `latexmk -pdf note.tex` using TeX Live, BibTeX, and the included `slopnote.sty`.

## AI Usage

OpenAI Dot developed the contraction by building a continuous Delzant approximation from chains of common polytopal unimodular refinements and interpolating by Minkowski sums.

## AI Reviewers

A separate OpenAI Dot agent checked the refinement, continuity, and contraction arguments.
