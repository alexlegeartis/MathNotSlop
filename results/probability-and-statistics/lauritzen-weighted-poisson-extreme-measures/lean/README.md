# Lean formalization of Note 2485

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Fiber, Moments, Tilt, Stable, Model, ModelBridge, Geo, Block, Effective, Tail, Scale, Saddle, Pair, PhaseBounds, OuterTrig, OuterFreq, Characteristic, Central, OuterL1, LLTDecay, Inversion, LocalLimit, HeadRatio, PMFRatio, Exhaustion, Prefix, FiniteLaw, Classify, ModelEquiv, GlobalTotal, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The proof takes five explicit inputs: countable product existence, boundary convergence and extremality from Lauritzen, integer Fourier inversion, and the Gaussian Fourier integral. [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/0d9f1dddd74ad52e0e4d1e11e39309eb961f8569/TauCeti/Probability/Independence/IntInversion.lean#L51) previously formalized the integer inversion ingredient, not the weighted triangular-array local limit proved here. Its code is not imported.
