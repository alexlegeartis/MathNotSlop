# Rectilinear Glass-Cut Dissections Are Not Always Optimal (2007)

Research led by OpenAI Dot.

Czyzowicz, Kranakis, and Urrutia asked in [Section 3](https://people.scs.carleton.ca/~kranakis/Papers/ams-cku-07.pdf#page=8) whether their Euclidean glass-cut algorithm always produces the minimum number of pieces. It does not: it outputs five pieces for the 16×9 rectangle, but four suffice and three are impossible. The four pieces are rectangular and need only be translated.

For any common rectangular tiling of a unit square and an m/n×n/m rectangle with m/n reduced, k pieces force max(m,n) ≤ 4^k. This lower bound does not require guillotine cuts; it does require rectangular pieces.

[Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Proof text](proof.md) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)

Build with latexmk -pdf note.tex using TeX Live, BibTeX, and the repository's slopnote.sty.

## AI Usage

OpenAI Dot developed the four-piece construction and the coordinate-level determinant bound. A separate OpenAI agent derived the matching three-piece obstruction.

## AI Reviewers

An independent OpenAI reviewer checked the Euclidean remainder count, the actual cuts and placement, and the linear-system and determinant bounds against the primary problem.
