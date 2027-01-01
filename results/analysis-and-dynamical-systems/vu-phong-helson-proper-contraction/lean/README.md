# Lean formalization of Note 1601

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: CZero, Fourier, Reciprocal, Calc, Weak, Interpolation, Hull, Orbit, OrbitInterp, Realize, StrictSup, Weight, Renorm, RefTransfer, NewNorm, Attain, DualStrict, BidualStrict, Spec, Dual, DualSep, Family, GroupBridge, FinalFacts, Statements, Assemble, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The six external inputs are Körner’s pseudofunction theorem, complex c₀ duality, the Krein–Šmulian hull theorem, the DFJP gauge construction, a Wiener local reciprocal and the Helson-null theorem. See the note for the precise hypotheses.

Zichen Wang’s [ReasLib formalization of real c₀ duality](https://github.com/imathwy/rockafellar_sum/blob/bb800394fdd0bb8472dddaaf6424573a21ff1975/ReasLib/FunctionalAnalysis/SequenceSpace/C0/Dual.lean#L254) treats real sequences on ℕ, not the complex sequences on ℤ used here. We do not import it.
