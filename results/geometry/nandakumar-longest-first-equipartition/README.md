# Longest-First Cuts Can Lose (2015)

[PDF](note.pdf) · [Proof](proof.md) · [LaTeX](note.tex) · [Citation](CITATION.bib)
Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

**Status:** Counterexample to the greedy rule proposed in [Nandakumar (2015), Conjecture 2](https://www.openproblemgarden.org/op/convex_equipartitions_with_extreme_perimeter). In a convex quadrilateral, choosing the longest available cut first gives three equal-area convex pieces with strictly smaller total perimeter than another two-cut partition. The two competing cuts meet only at the boundary. This does not resolve general Conjecture 1 or find the true optimum. Conjecture 1a was proved separately by Ali Uyar.

- [Article source](note.tex)
- [Exact replay](verify.js) (run `node verify.js`, no packages)
- [References](refs.bib)
- [Project citation](CITATION.bib)

[verify.js](verify.js) independently reproduces the exact rational area and squared-length arithmetic.
