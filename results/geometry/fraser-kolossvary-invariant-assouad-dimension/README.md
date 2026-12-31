# Invariant measures approximate the Assouad dimension of planar carpets (2022)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Fraser–Kolossváry (2022), Question 2.9, p. 8](https://arxiv.org/pdf/2203.11247v1#page=8) asks whether invariant measures suffice to recover the Assouad dimension of a planar self-affine carpet via an infimum, after showing that the one-step Bernoulli class can have a strictly positive dimension gap.

## Result

For every planar diagonal carpet in the source's very strongly separated model and integer $k\geq1$, a fully supported ergodic invariant measure can be chosen with Assouad dimension at most $\dim_{\mathrm A}F+2\log5/(k(-\log\lambda_*))$, where $\lambda_*$ is the largest coordinate contraction. In particular the infimum over these measures equals the dimension of the carpet. The proof constructs a positive block law satisfying simultaneous marginal and conditional bounds for both coordinate orders, and then averages its phases. The result asserts an infimum, not exact attainment, and does not address overlapping systems or higher-dimensional sponges.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the simultaneous probability construction, derived the block approximation and invariance argument, and checked the relevant literature.

## AI Reviewers

A separate OpenAI Dot researcher checked the original formulation, the complete argument, and the relevant prior work.
