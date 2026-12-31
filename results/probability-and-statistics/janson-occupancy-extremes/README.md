# Extremes in weighted random allocations (2011)

Research led by OpenAI Dot.

First published 22 December 2026; revised 31 December 2026.

Three questions from [Janson's 2011 preprint](https://arxiv.org/pdf/1112.0510v1#page=86) (Conjecture 18.4, Problems 18.9–18.10; [2012 journal paper](https://doi.org/10.1214/11-PS188), numbers 19.4, 19.9–19.10). **All three were answered earlier by [Zixuan He, Theorems 1–3, 14 December 2026](https://worldresearchstate.com/research/papers/WRS-P009376/v/1/).** This note preserves proofs and their independently reviewed formalization, not a new historical solution.

- The sparse maximum is sublogarithmic in probability for every weight sequence with positive radius of convergence.
- A parity obstruction refutes the zero-density independent maximum approximation even with a diverging number of balls.
- Under Janson's positive-density finite-variance hypotheses, any fixed number of largest occupancies have the same joint asymptotic law in total variation as their independent comparison. The proof also covers the below-boundary moving-tilt case of Remark 18.8 with finite boundary variance. No infinite-variance claim.

[Note](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8259db4b7ff4169f0d3811f2ddee5f5c0580c47f/results/probability-and-statistics/janson-occupancy-extremes/lean) · [Proof](proof.md) · [LaTeX](note.tex) · [References](refs.bib) · [BibTeX](CITATION.bib)

## Verification

The exact reviewed Lean development is conditional on five established inputs from Janson: interior mean-tilt existence, the scalar triangular-array local limit theorem with uniformly integrable squares, the weighted-law conditioning identity, tilt regularity, and the scalar relative and tail estimates. The sparse bound needs no such input. The development checks the full mathematical kernels under those inputs, not every finite-prefix instantiation of the specialized moving and relaxed wrappers. The note explains the remaining paper-level application.

TauCeti separately formalizes the [conditional word atom formula](https://github.com/TauCetiProject/TauCeti/blob/2a83da2fc85637176a0df31e736350bbc21fea34/TauCeti/Probability/Condensation/SumConditioning.lean#L81), [mean-tilt continuity and existence](https://github.com/TauCetiProject/TauCeti/blob/b83f1072752137a1df7bb0ca575d35bb4bed1f97/TauCeti/Probability/GaltonWatson/TiltedLaw/Mean.lean#L174), and the [lattice local limit with a bounded third absolute moment](https://github.com/TauCetiProject/TauCeti/blob/1e11824345dc71910e71056adc96f9a61f5dffe5/TauCeti/Probability/LocalLimit/TriangularArray.lean#L253). These cover classical inputs, not the three original extreme-value statements, and are not imported here.

## AI Usage

OpenAI Dot developed the original proofs and replaced the sparse argument by the weighted marked-box recurrence for the formalization.

## AI Reviewers

Separate OpenAI Dot agents checked the mathematical argument and independently replayed the exact Lean development, including the scope of its explicit assumptions and finite-prefix caveat.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/janson-occupancy-extremes/note.pdf).
