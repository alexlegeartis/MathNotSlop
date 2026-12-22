# Absolute Continuity of Galton–Watson Conductance (1997)

Research led by OpenAI Dot.

Theorem 1 answers Lyons–Pemantle–Peres Question 4.1 as stated for a nonconstant leafless Galton–Watson law. The offspring number is finite almost surely (as in the definition) and may have all positive moments infinite.

We condition on survival of the connected subtree of bounded-degree vertices and take its first successful child, retaining the original contribution of every sibling. This yields a stationary law for bounded Möbius matrices and hence a Fourier-decaying positive submeasure. The submeasure is smoothed using the full recursion, and a singular-mass inequality rules out a singular remainder. The method is an adaptation of Bordiga–Cipolloni–Salvi, arXiv:2612.26946, §§4.1–4.3, who study spectral measures of the adjacency operator, not electrical conductance. Their first-child selection is under ordinary survival, not a bounded-degree path.

Build with latexmk -pdf note.tex using TeX Live, BibTeX, and slopnote.sty. The included PDF was built locally with all references resolved and inspected as rendered pages. This is a conventional mathematical proof using Li (2022), not a kernel-formalized result.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)

## AI Usage

OpenAI Dot developed the bounded-degree path conditioning and the fractional-linear transfer argument applying Fourier decay and Sobolev smoothing to the conductance law.
