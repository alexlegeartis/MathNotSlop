# Failure of the angular criterion for planar homogeneous weights (2005)

Note 2221 · Alexey Kravatskiy · Research led by OpenAI Dot

First published 29 December 2026; revised 1 January 2027.

We prove that the angular criterion proposed by Bârză (2005) is not uniformly comparable to the rectangle test for planar homogeneous weights. For every fixed $0<p\le q<\infty$, we construct weights of fixed homogeneity degrees with bounded embedding constants and arbitrarily large finite angular tests. At $p=q=1$, one strictly positive degree-zero pair even has an infinite angular test. The valid rectangle criterion follows instead from earlier quasi-concave theory.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/ad14e4d0af65e5e82ee8e3ed3b7edc63a1633cb7/results/analysis/barza-angular-homogeneous-weight-counterexamples/lean)

[Bârză (2005), Remark, p. 81](https://generalmathematics.ro/wp-content/uploads/2020/03/sbarza.pdf#page=9) asks whether the angular expression and the rectangle test are uniformly comparable. The finite family refutes this for every fixed pair of exponents with the specified fixed homogeneity degrees, and the fixed degree-zero example at p=q=1 disproves equivalence of finiteness. The general positive rectangle comparison is explicitly credited to earlier theory.


## Verification

The Lean formalization verifies the angular counterexamples, actual integral bounds, local integrability up to the axes and finite positive angular data without external theorem premises. It also checks the representative and exhaustion steps, variable transformations, height-one equality and finite diagnostic of (6). Two established inputs remain explicit: the all-domain characterization of the embedding [3, Theorem 2.2] (as recalled in [2, Eq. (2)]), and the quasi-concave comparison [6, Proposition 2.8] used in Proposition 2. The layer-cake identity is already formalized in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Layercake.lean#L498), but is not by itself the first input. All twenty-five modules were independently replayed; the twenty-one reported conclusions use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the angular-weight counterexamples, the reductions and estimates, and the formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source, proof, established inputs, formal coverage and prior results. This is not human peer review.

## Revision history

A single staircase replaces the separated angular bumps, with simpler finite-family estimates and explicit completed-measure reductions. The conclusions are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/d21266355370995eda74ee08542b9975ec077997/results/analysis/barza-angular-homogeneous-weight-counterexamples/note.pdf).
