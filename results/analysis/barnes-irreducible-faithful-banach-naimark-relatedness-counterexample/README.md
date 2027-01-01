# A faithful irreducible representation not Naimark-related to a $*$-representation (1977)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 27 December 2026; revised 1 January 2027.

We give a negative answer to a question of Barnes (1977): a continuous irreducible Banach representation need not be Naimark-related to a $*$-representation even when both representations are faithful. We represent the analytic Wiener algebra using a quasinilpotent operator of Read. Bernstein polynomials with a fixed cutoff show that such an operator cannot be intertwined with a bounded self-adjoint operator by a closed injective densely defined operator with dense range unless both operators vanish.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/85d918ef42191c5a6f5fdd6d6c5919c48619ba21/results/analysis/barnes-irreducible-faithful-banach-naimark-relatedness-counterexample/lean)

[Barnes, §7 Question 4, p. 24](https://msp.org/pjm/1977/72-1/pjm-v72-n1-p02-s.pdf#page=21). Topological irreducibility, equal kernels, genuinely closed and possibly unbounded intertwiners. Not the related problem on C*-algebras or the Hilbert-space invariant-subspace problem. Earlier method of using Read operators in representation theory credited.

## Verification

The Lean formalization verifies the theorem on the actual complex Banach and Hilbert spaces $\ell^1$ and $\ell^2$, including the two faithful representations, star preservation, irreducibility, equal kernels, and exclusion of every possibly unbounded closed injective dense-range intertwiner with dense invariant domain. The closed-intertwining lemma holds for arbitrary complex Banach and Hilbert spaces; the disk spectrum, nonsymmetry and forced target unitality are also checked.

Four established results remain explicit inputs: the classical analytic Wiener algebra with its coefficient realization [7, p. 220]; Read's existence theorem [9]; the Gelfand spectral-radius formula [5, Theorem 3.1.30]; and the isometric continuous functional calculus for self-adjoint operators [8, Theorem 2.1.13]. The involution, separability, representation maps, decay and closed-graph argument are proved from these. The generic [Gelfand formula](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean#L133) and [self-adjoint calculus](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L183) already have Mathlib formalizations, treated as theorem inputs rather than imported in the checked development. Mathlib's [Bernstein approximation theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Bernstein.lean#L182) is imported and used. Fourteen modules were independently replayed; twelve axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the reduction to Read's operator, the closed-intertwining obstruction, revised constructions and formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying fourteen modules. This is not human peer review.

## Revision history

This revision replaces the interval multiplication representation with a diagonal representation and uses one fixed cutoff in the Bernstein argument. The faithfulness argument is simplified and formal verification and prior credits are added. The theorem is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/barnes-irreducible-faithful-banach-naimark-relatedness-counterexample/note.pdf).
