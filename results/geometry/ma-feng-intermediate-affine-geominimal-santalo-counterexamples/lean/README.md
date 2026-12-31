# Lean formalization of Note 1803

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Jet, Integration, Density, Jensen, Scalar, Geometry, RankTwo, Gram, SphereMean, Positive, Endpoints, Common, Translation, Scaling, BodyQuality, Curvature, MixedVolume, Main.

See Main.lean for the statements and the Verification section of the note for their scope.
The general Taylor and rectangular determinant identities already have Mathlib formalizations, e.g. [Taylor remainder](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/Taylor.lean#L348) and [the Weinstein–Aronszajn determinant identity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean#L401). The particular normalized cubic remainder and rank-two polynomial identity remain explicit typed inputs here. This is not a claim of prior formalization of the Ma–Feng conjectures.
