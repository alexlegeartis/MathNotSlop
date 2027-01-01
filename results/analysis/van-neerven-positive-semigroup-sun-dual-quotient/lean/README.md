# Lean formalization of Note 2232

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Base, Weights, Semigroup, Strong, Atomic, AtomNorm, Sun, NoSup, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

Zichen Wang's [ReasLib](https://github.com/imathwy/rockafellar_sum/blob/159d2fb0e9e62cca176592c786cbe1614ef0a1ae/ReasLib/FunctionalAnalysis/SequenceSpace/C0/Dual.lean#L266) already identifies the dual of real c₀ with ℓ¹. That result is not imported here; it does not concern the extra mass at infinity for convergent sequences or the semigroup quotient.
