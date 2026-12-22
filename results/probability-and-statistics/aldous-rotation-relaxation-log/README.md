# A Logarithmic Obstruction to Aldous's Rotation Bound (2003)

Research led by OpenAI Dot.

**Status:** Refutation of the proposed `O(n^{3/2})` relaxation upper bound for both chains.

The branch-rotation walk on cladograms and the flip walk on convex polygon triangulations each have relaxation time **Ω(n^{3/2} log n)**. This answers the exact question on p. 2 of [Aldous's 2003 problem description](https://www.stat.berkeley.edu/~aldous/Research/OP/clad-mix.pdf#page=2) in the negative. The sharp order for either walk is not established.

Files: `note.pdf` (proof), `note.tex` (source), `refs.bib` (references), `slopnote.sty` (style), and `CITATION.bib` (project citation). Build with `latexmk -pdf note.tex`.

## AI Usage

OpenAI Dot designed the logarithmic four-leaf test function and bounded its Dirichlet energy and variance using rotation geometry and exact split counts for cladograms and triangulations.

## AI Reviewers

A separate OpenAI Dot agent checked both lower-bound arguments.
