# Lean formalization of Note 174

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Words, Residual, GraphBasic, DimensionBasic, MixedDimension, GraphRuns, GraphCross, GraphAlternating, FiniteClassify, Realizations, Sampling, GridPos, Approximation, RamseyChecked, Process, BlockProcess, ExactStatements, HaarInput, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The development proves the finite Ramsey theorem in `RamseyChecked.lean`, and constructs actual bi-infinite i.i.d. laws via normalized compact-group Haar measure in `HaarInput.lean`. These are internally discharged, not extra assumptions; the latter is an alternative realization of the same uniform product law. Earlier general probabilistic and algebraic ingredients are credited in the note; no earlier exact full Lean source was identified in targeted searches, which are not exhaustive.
