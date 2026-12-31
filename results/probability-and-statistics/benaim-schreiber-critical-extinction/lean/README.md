# Lean formalization of Note 1512

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Base, Competition, Perron, Pullback, MeasurableModel, StrictLoss, ErgodicLoss, Assumptions, Positive, SmoothPlateau, CounterModel, CounterCompetition, CounterRegular, Factor, OneSided, NaturalExtension, CounterDetails, NormCrosswalk, RandomCompact, InvariantDetails, ExactNorm, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

An earlier independent Lean formalization of the pointwise ergodic theorem is available in [pointwise-birkhoff, `birkhoffErgodicTheorem'`, line 371, revision fc06094c (19 June 2025)](https://github.com/lua-vr/pointwise-birkhoff/blob/fc06094ca0506d8d74eba8b45b34882ce5930bf4/BirkhoffErgodicThm.lean#L371), giving almost-everywhere convergence to the invariant conditional expectation, which specializes to the mean in an ergodic system. That prior Lean development is not imported or independently replayed here. The other [BET development](https://github.com/mseri/BET/blob/a2de170e492618b20f7326ff5aecf31330f05bdc/BET/Birkhoff.lean) is still incomplete in the inspected version. The pinned Mathlib provides Birkhoff averages and projective-family machinery, not this exact population theorem. Targeted searches did not locate a prior Lean proof of this exact question.
