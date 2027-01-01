# The Lower Assouad Dimension Need Not Be Attained by Any Fully Supported Measure (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 30 December 2026; revised 1 January 2027

## Original question

[Käenmäki–Lehrbäck (2016), Question 5.4, p. 12](https://arxiv.org/pdf/1609.03325v1#page=12) ([published in 2017, p. 183](https://intlpress.com/site/pub/files/_fulltext/journals/arkiv/2017/0055/0001/ARKIV-2017-0055-0001-a008.pdf#page=19)) asks whether the lower dimension of a complete, finitely doubling, uniformly perfect metric space can strictly exceed the lower regularity dimension of every fully supported measure. [Fraser (2020), Question 17.2.1, p. 245](https://arxiv.org/pdf/2005.03763v1#page=257) asks for such a compact Euclidean set, with the measures required to be doubling. The question also appears in the [author's Chapter 17 update of 8 January 2025](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=2).

## Result and scope

Both linked questions have affirmative answers. An explicit perfect compact set $F\subset[0,1]$ has $\dim_LF=\dim_AF=\log_5 3$, yet $\dim_L\mu<\log_5 3$ for every finite positive Borel measure with full support on $F$, even without the doubling assumption. A tree with periodically deficient branching and escape subtrees gives the construction. The gap depends on the measure; the supremum is still $\log_5 3$ by the known variational identity.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/f4d4bdf1ee7e123528912fb177af6b08eb3cd3be/results/geometry/kaenmaki-lehrback-lower-assouad-dimension-nonattainment/lean)

## Verification

Independent replay verified all sixteen Lean modules; the original two existence statements, exact Euclidean realization, and novel companions use no external mathematical premises. The known variational-identity companion takes the established approximate-attainment theorem as an explicit input, unrelated to the original answers. The proof here follows the checked Euclidean cylinder mass and greedy survivor argument.

## AI Usage

OpenAI Dot developed the construction, searched the related literature, and prepared the proof and its formalization.

## AI Reviewers

Separate OpenAI Dot agents checked the mathematical argument, the exact source questions, the related literature and the formalization; the latter was independently replayed. This is AI review, not human peer review.

## Revision history

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/kaenmaki-lehrback-lower-assouad-dimension-nonattainment/note.pdf), same theorem. This revision gives the greedy survivor argument directly on Euclidean cylinders and connects it to the checked ultrametric construction.
