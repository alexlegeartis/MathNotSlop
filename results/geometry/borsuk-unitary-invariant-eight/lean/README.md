# Lean formalization of Note 28

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Base, Weights, Spectral, Covers, Invariant, CompletionScalar, Projector, Radial, Extensions, Phase, Axis, Analytic, CapOverlap, Unitary, RelativeBoundary, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The two explicit inputs use classical ingredients available in Mathlib: [Hermitian spectral diagonalization](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Matrix/Spectrum.lean#L141) and [orthonormal-basis extension](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L1047). These results are not imported here. [Alex Chengyu Li](https://github.com/crabsatellite/borsuk-number-complex-projective-plane/blob/df10a69de73d6096cea0226d450c7e512f9bdcf4/BorsukCP2Main.lean#L77) previously formalized the projector plane and individual fixed-spectrum cases.
