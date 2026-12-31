# Lean formalization of Note 1129

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Base, Continuity, Crossing, Laplace, Monotonicity, Asymptotic, Convexity, Threshold, Classification, KernelCalculus, Certificate, Tail, Compact, Large, GaussianPoly, Boundary, ScaleGaussian, HermiteNorm, EulerMaclaurin, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

Earlier formalizations of these classical ingredients (not imported by this development) include Tau Ceti's [probabilists' Hermite Gaussian orthogonality](https://github.com/TauCetiProject/TauCeti/blob/6b75f1d1c6cf06a1031b635569ca5e8b5d8cc850/TauCeti/Analysis/SpecialFunctions/Hermite/Orthogonality.lean#L137), July 2026, and the [all-order finite-interval Euler–Maclaurin formula](https://github.com/TauCetiProject/TauCeti/blob/aaa8129d90004c0abb8950386336c27cf195f087/TauCeti/Analysis/Asymptotics/Sum/EulerMaclaurin.lean#L145), November 2026. Google DeepMind PaperLib contains the [exact physicists' Hermite full-line orthogonality](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/OrthogonalPolynomials/DiscreteOrthogonality.lean#L516), including the squared norm used here, and [finite-interval Euler–Maclaurin summation](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/Asymptotics/EulerMaclaurin.lean#L613), December 2026. The finite-interval formula is a component of, rather than a checked derivation here of, the exact half-line L¹ bound with coefficient 4ζ(16)/(2π)¹⁶. None of these declarations asserts the Mathieu-inequality classification.
