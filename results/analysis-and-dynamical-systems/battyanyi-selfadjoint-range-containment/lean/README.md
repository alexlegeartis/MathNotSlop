# Lean formalization of Note 1602

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: RangeLemma, InvertibleV, Parts, Reduction, Answer, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The proof uses previously formalized general functional analysis in Mathlib, including [`ContinuousLinearMap.orthogonal_range`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L201), [`ContinuousLinearMap.isUnit_iff_bijective`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Operator/Banach.lean#L460), and [`InnerProductSpace.rankOne_apply`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L326). These provide standard orthogonal range, invertibility and rank-one operator facts, not a formalization of the strict-containment question. No earlier exact full Lean result was identified in the targeted searches.
