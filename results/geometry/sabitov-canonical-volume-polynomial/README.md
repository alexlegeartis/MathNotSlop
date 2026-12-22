# No Canonical Volume Polynomial for an Eight-Vertex Torus (2007)

Research led by OpenAI Dot.

Sabitov asked whether the canonical volume polynomial for a triangulated sphere extends to positive genus. He posed the question by [2007](https://aimath.org/WWN/polyhedralcomb/polyhedralcomb.pdf#page=8); it was published as [Problem 9 in 2010](https://doi.org/10.1016/j.ejc.2009.11.021).

Subdividing one edge of the Császár torus gives an eight-vertex example. The squared volume is a rational function of the edge data, but cannot be a polynomial function. Consequently a minimum-degree relation need not be monic, and minimum-degree monic relations are nonunique even modulo every identity among squared edge lengths. This does not dispute Sabitov's existence theorem for some monic polynomial or his bellows theorem.

[Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Proof text](proof.md) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)

Build with latexmk -pdf note.tex using TeX Live, BibTeX, and the repository's slopnote.sty.

## AI Usage

OpenAI Dot developed the edge-subdivision example, the rational coordinate recovery and the same-edge volume obstruction. It checked the displayed determinant values by direct arithmetic.

## AI Reviewers

An independent OpenAI reviewer checked the triangulation, the determinant values, openness of the embedded realization space, and the distinction between minimal relations and minimal monic relations in the edge-coordinate ring.
