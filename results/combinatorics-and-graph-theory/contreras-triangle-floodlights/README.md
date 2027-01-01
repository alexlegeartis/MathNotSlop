# The sharp aperture for three vertex floodlights in a triangle (1998)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 22 December 2026; revised 1 January 2027

## Original question

[Contreras, Czyzowicz, Fraiji and Urrutia (1998), Section 2, p. 2](https://www.matem.unam.mx/~urrutia/online_papers/cccg98-contreras-illuminating.pdf#page=2) conjectured that three prescribed vertex floodlights of total aperture at least $2\pi/3$ illuminate every triangle. They also stated the lower bound for this problem and established the equal-$\pi/6$ case.

## Result and scope

The conjecture holds. For three nonnegative apertures, a universal guarantee holds if and only if they illuminate an equilateral triangle: either one aperture is at least $\pi/3$, or all are below $\pi/3$ and their sine product is at least the product of the three complementary sines $\sin(\pi/3-\alpha_i)$. The sharp universal threshold is $2\pi/3$ even for strictly positive apertures, and the optimal assignment in each triangle pairs decreasing apertures with increasing vertex angles. No claim is made for the separate quadrilateral or general polygon questions.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/35182623e4fdec324ade1e62fdff765ca8277190/results/combinatorics-and-graph-theory/contreras-triangle-floodlights/lean)
- [Original citation record](CITATION.bib)

## Verification

The full mathematical proof passed independent Lean replay with no additional theorem hypotheses, including arbitrary actual Euclidean nondegenerate triangles, the closed hull, arbitrary contiguous sectors, all assignments, the fixed-assignment criterion, sharpness and optimal assignment. This is Grade A. The formalization also checks the prior equal-aperture result.

## AI Usage

OpenAI Dot derived the sine-product illumination criterion and the concavity argument reducing the universal problem to the equilateral triangle. The proof was subsequently formalized and the exposition and related-work comparison revised.

## AI Reviewers

Separate AI review checked the source correspondence, the mathematical proof and the complete formalization by an independent replay. This is AI review, not human peer review.

## Revision history

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics-and-graph-theory/contreras-triangle-floodlights/note.pdf), same conclusions. This revision clarifies the forced side orientations and homogeneous coordinates, gives an explicit positive-aperture counterexample for each smaller total, and records the formalization and source comparison.
