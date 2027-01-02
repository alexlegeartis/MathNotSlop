# Regularly varying nonreciprocal solutions of Daróczy's equation (2001)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1028. Alexey Kravatskiy. First published 23 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We disprove the uniqueness of positive regularly varying solutions of Daróczy’s equation asked by Baron and Jarczyk (2001). For every positive continuous period-one profile $\psi$, we construct a positive continuous solution $f$ with $xf(x)=\psi(\log_2\log x)+o(1)$ as $x\to\infty$ and regular variation of index $-1$. The solution is strictly decreasing for Lipschitz profiles. Conversely every positive regularly varying solution in the measurable or Baire sense has index $-1$ and its slowly varying factor $L(x)=xf(x)$ satisfies $L(x^2)/L(x)\to1$.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib)
- [Original question](https://doi.org/10.1007/s000100050159) · [Lean](lean/) · [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/d4e29bbe6974e8b7c15c2efc5e9acb228802f7d6/results/analysis/baron-jarczyk-daroczy-regular-variation/lean) · [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/baron-jarczyk-daroczy-regular-variation/note.pdf)

The Lean formalization verifies the full construction, positivity, continuity, nonreciprocity and regular variation, with strict decrease for Lipschitz profiles, without external mathematical inputs (grade A for the negative answer to the original question). The necessity companion uses exactly two generic established inputs: the compact uniform convergence theorem and the two-sided square-ratio consequence of Potter’s bound, both in Bingham–Goldie–Teugels [3], Theorems 1.5.2 and 1.5.6(iii). Both use the stated Lebesgue measurable or Baire-property regularity, not arbitrary nonmeasurable functions. No particular asymptotic profile or desired index is assumed. The full note therefore has grade B coverage. All 18 accepted modules were independently replayed; all 153 audited declarations use standard Lean axioms.

## AI Usage

OpenAI Dot developed the log-log profile construction, deterministic averaging proof, finite telescoping necessity argument and Lean formalization.

## AI Reviewers

A separate OpenAI Dot review reconstructed the revised argument, checked the source scope, earlier literature and exact classical inputs, and independently replayed all accepted Lean modules. This is AI review.
