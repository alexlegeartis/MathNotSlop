# Density of modulus support functionals for the Kadets moment body (2019)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 22 December 2026; revised 1 January 2027.

We prove that the modulus support functionals of the particular closed convex moment body considered by Kadets, López, Martín and Werner (2019) are norm dense in the dual of complex $c_0$. We construct holomorphic disk self-maps fixing zero and approaching the identity in the Wiener norm, yet equal to one on small sets carrying Rajchman probabilities. Composing with an arbitrary polynomial yields actual modulus attainment on that moment body. The general question for closed bounded convex subsets of complex $c_0$ is not addressed.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/b5eec2b87345258a0a73be54129bf0e5b3e854e8/results/analysis-and-dynamical-systems/kadets-wiener-modulus-support-density/lean)

[Kadets, López, Martín and Werner (2019), Problem 5.1, p. 23](https://arxiv.org/pdf/1905.08272v2#page=23), published as Problem 13.50 (2020). Golinskii and Kadets (2021), Theorems 3.3 and 4.1 and Remarks 4.2–4.3, already give weak peaks, modulus attainment, composition and normalization; their Remark 4.3 leaves this density question open. Our argument establishes norm-small near-identity self-maps and uses these to prove density for this exact body only.

## Verification

The Lean formalization verifies both conclusions for the actual norm-closed convex body in $c_0$ and the $\ell_1$ pairing. Four explicit inputs are the real Cantor probability (proved above), holomorphic fractional Cauchy transforms [3, Chapter 1], the quantitative Bernstein estimate [6, Theorem VI.3.1], and polynomial boundary maxima [1, pp. 134–135]. The [prior Mathlib maximum modulus theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/AbsMax.lean#L387) gives the generic boundary-maximizer ingredient but is not instantiated here. Farzan Ahmed Hossain's [separate Lean proof of common-ratio Fourier decay](https://github.com/1337isnot1337/solved-conjectures/blob/1f0ead780f3b2f891d3ea4c1ba3c3e081b6c7468/lean/Conjectures/PisotRajchmanNormality/Bremont.lean#L128) covers the decay part of the Cantor input, not its lower mass estimate; it is not imported here. We use the standard identification $c_0^*\cong\ell_1$. All fifteen modules were independently replayed; five axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the near-identity map, the revised Cayley and Hölder argument, and its Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the mathematics, sources and formal coverage. This is not human peer review.

## Revision history

The Cayley construction and Hölder estimates replace the earlier Sobolev and Neumann estimates, with both conclusions unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/kadets-wiener-modulus-support-density/note.pdf).
