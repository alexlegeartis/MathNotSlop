# Sharp quasihyperbolic distance bounds in the unit ball (2010)

Note 2467. First published 30 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that, for the quasihyperbolic metric on the Euclidean unit ball in every dimension at least two, the exact range of distances at fixed positive distance ratio is a half-open interval. This answers Vuorinen’s Problem 6.3 (2010) negatively at every positive ratio and determines the optimal uniform distance-ratio ball inclusion radii. In dimension one the proposed inequality holds.

- [Original problem, arXiv v1 p. 21](https://arxiv.org/pdf/1101.4293v1#page=21) · [v2 p. 20](https://arxiv.org/pdf/1101.4293v2#page=20)
- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b121bc202245b7c6a7cdb044ea2407942ba21f17/results/analysis-and-dynamical-systems/vuorinen-quasihyperbolic-unit-ball-sharp-comparison/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/vuorinen-quasihyperbolic-unit-ball-sharp-comparison/note.pdf)

Grade B. The Lean formalization verifies the actual path-infimum metric on Euclidean spaces, the fixed-ratio range and its strict upper endpoint, counterexamples at every positive ratio and the explicit rational witness, both uniform ball inclusions and sharpness across centers, and the dimension-one assertions. Two established results are explicit theorem parameters: the unit-ball upper comparison of Klén, Vuorinen and Zhang (Lemma 2.9) and the classical half-space distance formula in Vuorinen (§3.4 and §4.1). The equality of the 1-Lipschitz time-cost model with the original weighted rectifiable length is justified in the proof at paper level, not separately formalized. All 22 accepted modules were independently replayed successfully; the 18 named theorem audits used only standard Lean axioms.

## AI Usage

OpenAI Dot developed the limiting equal-radius pair, sharp interval argument, explicit witness and Lean proof.

## AI Reviewers

A separate OpenAI Dot review checked the mathematical argument, exact question, established inputs, formal scope and independently replayed the accepted Lean sources.
