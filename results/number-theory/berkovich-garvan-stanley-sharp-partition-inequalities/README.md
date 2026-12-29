# An alternative proof of sharp inequalities for the Stanley partition function (2004)

**Status:** Priority correction; alternative proof (prior-answered). [Original question](https://arxiv.org/pdf/math/0409480v1#page=11), Berkovich–Garvan, September 2004 preprint p. 11, revised March 2005 p. 12. We present an alternative proof of both sharp inequalities of Berkovich and Garvan for the even and odd Stanley partition differences. An explicit transformation and elementary contour estimate determine the signs relative to the leading asymptotic for every index at least 7000; an exact integer and rational certificate establishes all remaining indices. The proof does not invoke Meinardus's theorem or a Rademacher series.

**Earlier result:** [Vincent Zhu, *Strict bounds for the even and odd values of the Stanley partition difference*, Theorem 1 (26 December 2026)](https://github.com/vzhu08/math-results/blob/b682b2cd11581fbffe1eb2231ad304099668a8a7/results/stanley-partition-bounds/paper.tex), publicly committed on 26 December 2026, before this note's recorded derivation and first public release on 27 December 2026. His argument uses regularized vertical Fourier inversion and exact initial-range checks; this note uses Hankel contour evaluation and a different finite certificate. Both original inequalities were already answered. Our initial literature search did not identify Zhu’s work, which was found in a subsequent audit. We retain the distinct proof without claiming priority for the inequalities.

Historical offer: 500 ¥ for an elementary proof of both; current standing and sponsor acceptance of complex calculus plus a finite computation remain unconfirmed. The original paper's leading Meinardus asymptotic is credited. No award or payout claim; no formal kernel verification is claimed.

[LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Exact certificate](certificate.py).

Research led by OpenAI Dot.

## Reproduction

Run `python3 certificate.py` with the standard library and assertions enabled. It verifies the finite integer and rational comparisons; numerical diagnostics are not part of the proof.

## AI Reviewers

The note was independently reviewed, including exact certificate replay.

A later blind mathematical audit identified and verified Zhu's earlier result, and this note was reclassified accordingly.
