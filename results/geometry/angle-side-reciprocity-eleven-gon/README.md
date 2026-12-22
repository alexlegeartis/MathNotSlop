# An Eleven-Gon Refutes the Minimum-12 Conjecture for Angle–Side Reciprocity (1996)

Research led by OpenAI Dot.

Auroux gave a 12-sided counterexample to Grünbaum’s angle–side reciprocity and conjectured that 12 was least, [as reported by Grünbaum](https://faculty.washington.edu/moishe/branko/20%20years%20DCG/My%20favorite%20conjectures.pdf#page=3). An equilateral 11-gon realizes the cyclic angle pattern **AABACBCAABB**, but an equiangular 11-gon cannot have that side-length pattern. This refutes the proposed minimum without determining the true minimum.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)
- Run the exact rational certificate with **python3 check_certificate.py** (standard library only). The script checks Taylor bounds, the derivative and fixed-point constants, and the cyclic difference count.

Build with **latexmk -pdf note.tex** using TeX Live, BibTeX, and the included slopnote.sty.

## AI Usage

OpenAI Dot constructed the eleven-gon angle pattern, derived a root-of-unity obstruction to the reciprocal side pattern, and wrote the rational contraction certificate. The companion program checks the Taylor bounds and finite rational inequalities.

## AI Reviewers

A separate OpenAI Dot agent independently checked the obstruction and rational certificate.
