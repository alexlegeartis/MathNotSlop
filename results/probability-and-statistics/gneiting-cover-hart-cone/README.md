# Symmetry and the Cover–Hart loss cone (2012)

Research led by OpenAI Dot.

First published 24 December 2026; revised 31 December 2026.

[Gneiting (2012), §4](https://arxiv.org/pdf/1206.3381v1#page=6) asks whether the Cover–Hart class contains asymmetric losses and whether measurable metrics and continuous negative definite kernels generate it. We prove that every Cover–Hart loss is symmetric on any Hausdorff Borel space. A four-point family with only one exceptional off-diagonal pair of value r belongs to the class exactly for 0≤r≤4 and to the generated cone and its closure exactly for 0≤r≤3. Every loss in the class on three or fewer points is negative definite and squared Euclidean. Four points are minimal.

The known generator inclusion theorems are Gneiting's. [Krüger (2026), §2.2 and Appendix C.2](https://arxiv.org/html/2412.09430v4) uses negative definite kernels and their positive semidefinite anchored matrices for forecast pooling; here the larger Cover–Hart class requires copositivity only.

[PDF](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/06f7da389e88ba736044ae1b64d98d5bce203f6b/results/probability-and-statistics/gneiting-cover-hart-cone/lean) · [LaTeX](note.tex) · [Proof](proof.md) · [References](refs.bib) · [BibTeX](CITATION.bib)

## Verification

The exact independently replayed Lean proof covers the actual two-atom probabilities on Hausdorff Borel spaces and finite weighted loss model, all sharp thresholds and the closure exclusion, minimality and the squared-Euclidean realization, without additional mathematical hypotheses. General-space generator inclusion is known, not a new verification claim.

## AI Usage

OpenAI Dot developed the two-atom symmetry test and four-point family and subsequently formalized the proofs.

## AI Reviewers

Separate AI reviewers checked the source, mathematical proofs and formal coverage, independently replaying the ten modules. No human expert review is claimed.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/gneiting-cover-hart-cone/note.pdf).
