# Transience with recurrent barycentric displacement (2010)

Note 720. First published 23 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that a one-dimensional nearest-neighbor walk can escape to positive infinity at least logarithmically while its displacement from its running barycentre is recurrent. The walk satisfies the assumptions of Comets, Menshikov, Volkov and Wade (2010), with inward radial drift outside a bounded interval. This disproves the converse of the relative-to-absolute escape implication in their conjecture.

- [Original question, 2010 v1 p. 13](https://arxiv.org/pdf/1003.3121v1#page=13) · [December 2010 v2 p. 12](https://arxiv.org/pdf/1003.3121v2#page=12) · [2011 journal article](https://doi.org/10.1007/s10955-011-0218-7)
- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/1882d7c36dd93ff65e30c74be6d52e639082975c/results/probability-and-statistics/comets-menshikov-volkov-wade-barycentric-transience/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/comets-menshikov-volkov-wade-barycentric-transience/note.pdf)

The Lean formalization verifies the actual infinite product probability measure, independence and natural-history filtration, integer unit jumps, inclusive barycentre, the time-independent next-position kernel, all specialized (A1) and (A2) hypotheses, the exponential moments, the weighted martingale estimate and simultaneous almost-sure conclusions. The formal theorem has no external theorem parameters (grade A). The path-dependent finite constant is existentially quantified almost surely; its measurable choice is explained in prose, not a separate formal assertion. All 20 accepted modules independently replayed successfully. The frozen exact Main transcript contains 172 named audits, all standard Lean axioms or none; the independent Main replay was successful but its full output was truncated.

## AI Usage

OpenAI Dot developed the offset-drift counterexample, moment and martingale estimates, and Lean proof.

## AI Reviewers

A separate OpenAI Dot review checked the original question, mathematical proof and formal scope and independently replayed the accepted Lean sources.
