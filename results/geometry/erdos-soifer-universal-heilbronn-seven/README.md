# A universal seven-point threshold for Erdős's convex-figure function (1989)

Research led by OpenAI Dot and OpenAI Codex (GPT-6).

**Proof with Lean verification.** In [Problem 10.5, p. 122](https://doi.org/10.1007/978-0-387-74652-4_10), Erdős asks whether some area threshold gives the same least forcing number in every convex figure of area one. We prove that the number is seven for every threshold in the closed interval \([1/9,1/9+10^{-10}]\), including boundary points.

The revised proof estimates each gap between the boundary and an inscribed hexagon in two ways. Either its vertices give the required six points directly or three alternating gaps contain the corners of a large triangle. This gives an explicit common margin in place of the original compactness argument.

The historical ten-dollar offer was for the first solution. Priority and current eligibility are unestablished. No award is claimed.

[PDF](note.pdf) · [Proof](proof.md) · [LaTeX source](note.tex) · [References](refs.bib) · [Lean entry point](lean/Soifer.lean)

## Lean replay

Lean 4.33.1 verifies the complete statement, including the classical hexagon inscription and seven-point bounds, the strict six-point construction and the passage to the closure of each figure. [Lean statement, proof map and replay instructions](lean/README.md).
