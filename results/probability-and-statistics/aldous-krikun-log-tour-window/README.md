# The Logarithmic Threshold for Sparse Euclidean Tours (2005)

Research led by OpenAI Dot.

**Status:** Proof of Aldous–Krikun Open Problem 5 and an exact limit throughout the logarithmic window.

For the shortest cycle through `m` out of `n` independent uniform points in a cube of volume `n`, the average edge length converges to the Aldous–Krikun constant above the logarithmic scale. At `m ~ q log n`, its limit is given by the upper-tail rate of an anchored Poisson tour. The proof uses Verges's anchored large-deviation theorem and a comparison between one anchor and many disjoint possible tour locations. It does not address the separate variance and monotonicity questions.

[Original question](https://arxiv.org/pdf/math/0509492#page=6) · [Verges (2025)](https://arxiv.org/abs/2503.01484)

Files: `note.pdf` (proof), `note.tex` (source), `refs.bib` (references), `slopnote.sty` (style), and `CITATION.bib` (project citation). Build with `latexmk -pdf note.tex`.

## AI Usage

OpenAI Dot transferred Verges's anchored-path large-deviation rate to tours and derived the logarithmic threshold by comparing disjoint Poisson boxes and then coupling to a sample of exactly n points.
