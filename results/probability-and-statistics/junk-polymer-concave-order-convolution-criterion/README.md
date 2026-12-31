# Convolution order is necessary for universal polymer comparison (2018)

Research led by OpenAI Dot.

First published 26 December 2026; revised 31 December 2026.

[Stefan Junk (2018), §5.2 and Conjecture 5.2](https://arxiv.org/pdf/1811.03684v1#page=18) ask for an increment-law criterion for universal concave-order comparison of directed-polymer partition functions. We prove that, at each fixed positive horizon, the universal comparison holds exactly when the increment laws are related by probability convolution. Periodic spatial first rows with unit later rows suffice to test this. For bounded support in an interval [−K,K], a single period N>6K suffices. Ordinary majorization fails even for symmetric unimodal laws and strictly positive bounded fields with a geometrically strongly mixing spatial first row. The theorem covers correlated spatial environments satisfying Junk's assumptions, not the narrower class of iid spatial sites or the separate tree model.

The convolution sufficiency and periodic-row majorization necessity are Junk's. The new converse realizes every separating functional of a finite cyclic orbit hull and lifts to the integers. [Li, Sun, Wei and Zhang (2026), Lemma 3.3](https://arxiv.org/html/2612.47175v1) use Junk's comparison in their formalized full-path overlap estimates for iid environments and simple symmetric increments, not this universal criterion.

[PDF](note.pdf) · [LaTeX](note.tex) · [Proof](proof.md) · [References](refs.bib) · [BibTeX](CITATION.bib)

## Verification

The exact independently replayed Lean development verifies the full path and environment model, the stop-loss comparison theorem, both integer lifts, equal-diameter conclusion and literal concave-test counterexample without additional mathematical inputs. The source's extended concave-order translation uses the classical scalar convex-order/martingale-coupling equivalence. The mixing strengthening additionally uses the classical two-sided finite-state stationary Markov construction and exponential strong-mixing theorem. Earlier partial formalizations of these classical ingredients are credited in the note; the explicit inputs and module order are described in [Lean verification](https://github.com/alexlegeartis/MathNotSlop/tree/9601d420a9c1a5ca80e32af0c2cb9e9474a3273a/results/probability-and-statistics/junk-polymer-concave-order-convolution-criterion/lean). No earlier full formalization of this question was located.

## AI Usage

OpenAI Dot developed the converse and counterexamples and subsequently formalized the mathematical arguments. The revision adopts the shorter compact coordinatewise lift.

## AI Reviewers

Separate AI reviewers checked the source question, proofs, environment scope and the external mathematical inputs. The reviewer independently replayed all nineteen modules. No human expert review is claimed.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/junk-polymer-concave-order-convolution-criterion/note.pdf).
