# Lean formalization of Note 1106

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Tail, Recurrence, Power, Distribution, Choose, Inclusion, Truncation, Approx, Simplex, Spline, Series, GTransform, Smooth, Words, HWords, Divide, Moments, GWords, Dilog, Endpoint, LogPair, Two, TwoEval, Constants, ActualD, SourceScope, Flat, PosIndex, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

[Cslib-frontier](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Foundations/Analysis/LaplaceTransform/Uniqueness.lean#L240) has an earlier formalization of Laplace uniqueness, not the scalar-product distribution theorem. Here uniqueness is an explicit input.
