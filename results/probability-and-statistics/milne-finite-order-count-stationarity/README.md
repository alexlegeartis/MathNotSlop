# Finite-order count stationarity without the next order (1971)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 30 December 2026; revised 1 January 2027.

For every positive integer $p$, we construct an infinitely divisible point process with $2^p$ homogeneous Poisson marginals that is stationary to order $p$, but not to order $p+1$. This answers Milne's (1971) question for arbitrary, possibly overlapping Borel sets. When multiplicities are allowed, the separation is possible with any fixed positive number of marks. For simple marked processes with $m$ marks, in contrast, order $m$ already implies strict stationarity.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/4f28e9c6752f9134021da40b48f25a6b7da8e0e1/results/probability-and-statistics/milne-finite-order-count-stationarity/lean)

[Milne (1971), §1.3, equation (3.5) and question p. 9](https://openresearch-repository.anu.edu.au/bitstreams/ab090b57-1f72-4b75-bb3c-fa127384be1a/download#page=19). The theorem uses arbitrary overlapping Borel sets and separate generating variables for every mark and common test set. The fixed-mark companion retains multiplicities, as permitted by the original uncollapsed count convention; the simplicity cap concerns simplicity at each marked location.

## Verification

The Lean formalization verifies the theorem and both companions on actual probability laws of Borel counting measures, including infinite divisibility, homogeneous Poisson marginals, extended counts, and the explicit nonsingular witness. It uses four established inputs: the general Poisson random-measure construction, mapping, superposition, Campbell, factorial-moment and Laplace formulas [Last–Penrose, Proposition 2.7, Theorems 3.3, 3.6, 3.9, 5.1, Corollary 4.10](https://doi.org/10.1017/9781316104477); uniqueness of finite-vector Laplace transforms and monotone exhaustion [Last–Penrose, Proposition 2.10, Proposition B.4](https://doi.org/10.1017/9781316104477); independent Poisson products [Last–Penrose, Theorem B.2, Corollary 3.7](https://doi.org/10.1017/9781316104477); and simple-process avoidance uniqueness [Last–Penrose, Theorem 6.11](https://doi.org/10.1017/9781316104477). The accompanying build proves the Haar projection step, not an additional premise. The determinant, cancellation, Vandermonde and shift witness are checked in Lean. All twelve modules were independently replayed, with 29 standard-only axiom reports.

The general Poisson random-measure [existence](https://github.com/lambdaclass/lean-extremevaluetheory/blob/97188239f14f8c367e4bb7b7af61d78b87c14825/ExtremeValueTheory/ForMathlib/Probability/PoissonRandomMeasure.lean#L913) and [Laplace functional](https://github.com/lambdaclass/lean-extremevaluetheory/blob/97188239f14f8c367e4bb7b7af61d78b87c14825/ExtremeValueTheory/ForMathlib/Probability/PoissonRandomMeasureLaplace.lean#L162) were separately formalized in Federico Carrone's ExtremeValueTheory library. Matteo Cipollina's SpinGlass library also formalizes the general [Poisson process law and Laplace functional](https://github.com/or4nge19/SpinGlass/blob/dc1d3820af6e443c09bd1177ec3e409cf0640d5c/Common/Mathlib/Probability/PointProcess/PoissonSuperposition.lean#L565), and the [second factorial moment formula](https://github.com/or4nge19/SpinGlass/blob/dc1d3820af6e443c09bd1177ec3e409cf0640d5c/Common/Mathlib/Probability/PointProcess/Mecke.lean#L782) for countable superpositions of finite-intensity processes. These components of the first input do not give the finite-order separation theorem and are not imported here.

## AI Usage

OpenAI Dot developed the construction, searched the related literature and prepared the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and formal correspondence, independently replaying twelve modules. This is not human peer review.

## Revision history

The proof now uses explicit binary-code and Vandermonde witnesses, with a direct enlarged-window integrability estimate and an explicit verification of the marginal rates. The theorem and fixed-mark scope are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/14410d99e99aa60267840a23c3f63229b36ba4db/results/probability-and-statistics/milne-finite-order-count-stationarity/note.pdf).
