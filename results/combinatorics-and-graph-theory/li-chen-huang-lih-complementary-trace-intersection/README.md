# Maximum intersecting families on two complementary trace levels (2013)

Note 1191. First published 24 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

We classify all maximum intersecting families of $k$-sets whose intersection with a specified $n$-set has one of two complementary sizes $c,d$, answering Problem 12 of Li, Chen, Huang and Lih. Their Lemma 13 already gives the inside-star answer for sufficiently large complements. The classification treats all complement sizes, including all equality cases and both star types in a tie, and holds without the original restriction $n<2k-3$.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Original journal Problem 12, §5 p. 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i3p38/pdf/#page=7) · [arXiv:1304.1861v1, p. 10](https://arxiv.org/pdf/1304.1861v1#page=10) · [DOI](https://doi.org/10.37236/3213)
- [Lean sources](lean/) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/eeab6d048f5a3c06f36ffe517f967588335aeacd/results/combinatorics-and-graph-theory/li-chen-huang-lih-complementary-trace-intersection/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/e99aeaa580192520565c43dec8f01d61219fad27/results/combinatorics-and-graph-theory/li-chen-huang-lih-complementary-trace-intersection/note.pdf)

The actual finite family model, all four regimes and equality cases, both cardinal formulas and larger parameter range are verified from one explicitly typed known mathematical input: the iterated Lovász shadow theorem with equality for positive lower ranks. The replacement proof uses finite-product secants and direct complement-shadow expansion, not the older derivative/averaging argument. Earlier Mathlib integer-threshold shadow and EKR-size proofs are credited as related ingredients, not the full required real-parameter equality theorem.
