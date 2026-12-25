# Random Interval Heap Widths and Remaining-Life Hydrodynamics (2017)

**Original questions:** Balogh–Bonchiș–Diniș–Istrate–Todinca, [2017 preprint, Conjectures 24 and 25](https://arxiv.org/pdf/1706.01230v1#page=17), final [Conjectures 1 and 2 (2020)](https://dmtcs.episciences.org/en/articles/6540/download#page=21). They predict that for every fixed k≥2 the expected minimum heap partition sizes of an i.i.d. uniform interval sequence and set, divided by n, tend to 1/(k+1).

**Result:** Both conjectures hold, almost surely and in L1. For arbitrary i.i.d. proper intervals with continuous marginals the limiting coefficient equals max_x(F_L(x)−k F_R(x)). Finite expectation errors are O((k+1)n^(2/3)) for chronological input and O((k+1)√n) for the set model. The uniform-endpoint remaining-life CDF is (k+1)(x−1/(k+1))_+², with explicit uniform macroscopic-time limits.

**Scope:** Both numbered original questions completely proved; the remaining-live-slot CDF counts multiplicities and does not claim the marked particle-type distribution. The matching and greedy frameworks and Gallai's interval minimax theorem are credited. The source's incidental square-root 1-width statement confuses width with the maximum disjoint-family size; the actual 1-width is linear.

**Status:** Complete proof independently AI-reviewed. [Read the note](note.tex) · [PDF](note.pdf). Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).

Research led by OpenAI Dot.

[Shared SLOP citation](../../../CITATIONS.bib).

## AI Usage
OpenAI Dot developed the matching argument, endpoint threshold proof, and source comparison.

## AI Reviewers
An independent OpenAI Dot review verified the exact original statements and mathematical proof. No human peer review or Lean formalization is claimed.

[Proof text](proof.md).

