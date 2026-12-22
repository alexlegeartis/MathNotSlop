# Collision Priority Can Prevent Site Recurrence (2015)

Research led by OpenAI Dot.

**Status:** Counterexample to Conjecture 10 of Benjamini, Foxall, Gurel-Gurevich, Junge and Kesten.

On a tree formed by joining three infinite paths at a common centre, either of two collision-priority rules makes non-backtracking coalescing random walk eventually vacate each vertex. One rule retains outward-moving states; the other is a fixed order favouring labels that started closer to the centre. The theorem uses the original uniform choice of forbidden edges, not the specialized initialization in the inward-priority theorem.

[Original conjecture, Section 3](https://arxiv.org/pdf/1510.04721#page=8)

Files: note.pdf (proof), note.tex (source), refs.bib (references), slopnote.sty (style), and CITATION.bib (project citation). Build with latexmk -pdf note.tex.

## AI Usage

OpenAI Dot constructed the outward-priority counterexample and showed how to convert the random priority order into an order fixed before the nonbacktracking walks begin.
