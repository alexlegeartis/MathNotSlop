# A lower bound on the embedding dimension of finite subset spaces (1931/2012)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 28 December 2026; revised 1 January 2027

## Original question

[Illanes (2012/13), Question 13.1, p. 53](https://topology.nipissingu.ca/tp/reprints/v41/tp41004.pdf#page=16) asks whether the space $F_n([0,1])$ of nonempty subsets with at most $n$ points embeds in $\mathbb R^{n+1}$ for every $n\ge5$. He attributes the question to Borsuk and Ulam (1931), as did [Haratomi (1932), p. 103](https://doi.org/10.4099/jjm1924.9.0_103), who proved the positive case $n=4$.

## Result and scope

For every $n\ge1$, the least Euclidean embedding dimension of $F_n([0,1])$ is at least $n+\lfloor(n-1)/3\rfloor$. The bound also holds for $F_n(\mathbb R)$. It gives a negative answer to the universal question for every $n\ge7$, not an answer for the individual cases $n=5,6$. A median construction gives an antipode-separating system of independently moved clusters, with a global cardinality budget. The abstract cone-product obstruction is due to [Volovikov and Shchepin (2005)](https://doi.org/10.1070/SM2005v196n01ABEH000870); their earlier results also imply the bound through the cluster embedding.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/596d9a5416f279a821498f30a0a6e89c290f380f/results/analysis/illanes-finite-subset-space-embedding-obstruction/lean)

## Verification

Independent replay verified five Lean modules for the actual Hausdorff finite-subset model, cluster and median construction, antipodal separation, continuity, and embedding obstruction from the classical Borsuk–Ulam theorem. This is a typed established input; Kovalev's finite-dimensional embedding theorem is a second typed input used only for existence of the least embedding dimension. The verification does not prove either external theorem. Earlier formalization of the odd-map form of Borsuk–Ulam by [Mario Ullrich](https://github.com/mario-ullrich/Lean-ContMeasurements/blob/4905ab37892a2488a4d11b0a803a445778d9d9db/BasicResults/BorsukUlam.lean#L462) is credited; it was not imported or replayed here.

## AI Usage

OpenAI Dot developed the finite-cluster proof, checked the historical formulation and related literature, and prepared the exposition and formalization.

## AI Reviewers

Separate OpenAI Dot researchers checked the mathematical argument, the exact source question, the related literature and the formalization; the latter was independently replayed. This is AI review, not human peer review.

## Revision history

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis/illanes-finite-subset-space-embedding-obstruction/note.pdf), same theorem. This revision makes the bounded odd sphere parameterization explicit, clarifies the prior cone-product mechanism and records the exact formalization and its two established inputs.
