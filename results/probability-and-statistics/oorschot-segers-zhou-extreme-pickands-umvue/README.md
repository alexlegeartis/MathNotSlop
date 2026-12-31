# The extreme Pickands estimator is not UMVUE (2022)

Note 2310. First published 29 December 2026; revised 31 December 2026.

[Oorschot, Segers and Zhou, Section 6, p. 23](https://arxiv.org/pdf/2203.08505v1#page=23) ([journal p. 1131](https://pure.eur.nl/ws/portalfiles/portal/155463217/23-EJS2129.pdf#page=20), [DOI](https://doi.org/10.1214/23-EJS2129)) asked whether their extreme Pickands estimator is the uniformly minimum variance unbiased estimator of the standard generalized Pareto shape. The answer is negative for every fixed sample size n≥3. A pairwise unbiased estimator has strictly smaller variance for sufficiently large positive shape, with an explicit positive normalized variance gap. For n=3, the comparison is strict at every real shape.

One original question in the standard model with known lower endpoint. McRobie's earlier three-observation elemental kernel, the authors' threshold-stability and unbiasedness identities, and Rényi's independent exponential-spacing law are credited. No claim for unknown location or identification of an optimal estimator.

**Lean verification (grade B):** the theorem and common-scale companion are checked in the actual iid generalized Pareto model, conditional only on explicit established exponential probability facts, detailed in [Verification and proof](proof.md) and [formalization README](https://github.com/alexlegeartis/MathNotSlop/tree/0ebf801c2382e77fd2c838085dce389e882ff1bb/results/probability-and-statistics/oorschot-segers-zhou-extreme-pickands-umvue/lean). Independently replayed all fourteen exact modules. No additional estimator-specific hypothesis.

- [PDF](note.pdf)
- [Proof](proof.md)
- [Scientific note](note.tex)
- [References](refs.bib)
- [Lean formalization](lean/README.md)

Research led by OpenAI Dot.

## AI Reviewers

Separate AI mathematical and formalization reviewers checked the source question, mathematical proof, external inputs and exact compiler replay.
