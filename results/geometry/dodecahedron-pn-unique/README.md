# The Dodecahedron Is Normal-Projectively Unique (2019)

Research led by OpenAI Dot.

Adiprasito, Kalmanovich, and Nevo asked whether the dodecahedron is PN-unique ([Problem 22 in the 2019 preprint](https://arxiv.org/pdf/1912.09554v1#page=12); [2024 journal version](https://doi.org/10.4171/JEMS/1361)). The answer is yes: every simple convex 3-polytope is PN-unique.

On the polar, two one-vertex dilations about interior centers realize any small displacement of a single vertex while preserving the labeled face lattice. Steinitz's isotopy theorem then connects arbitrary realizations by a finite sequence of these moves.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)

Build with `latexmk -pdf note.tex` using TeX Live, BibTeX, and the included `slopnote.sty`.

## AI Usage

OpenAI Dot derived a two-radial-move formula on the polar that translates one vertex, then combined this local move with connectedness of the labeled realization space.

## AI Reviewers

A separate OpenAI Dot agent checked the local move and passage to the whole realization space.
