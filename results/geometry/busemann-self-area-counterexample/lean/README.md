# Lean verification: the explicit Busemann counterexample in three dimensions

[Endpoint.lean](Endpoint.lean) checks a smooth centrally symmetric counterexample with radial polynomial `(405 − 105 z² + 315 z⁴ − 231 z⁶)/400`. Its normalized Busemann area is less than `9997/10000`. It checks the three-dimensional refutation, not the separate local-minimum theorem in dimensions four and higher.

The endpoint takes these standard geometric facts in an explicit interface:

- The zonal support-function criterion on the Euclidean two-sphere: for a positive even support function p with positive spherical curvature operator ∇²p + pI, the polar body has radial function 1/p.
- Polar integration in the central plane and the even cosine-moment formula for a zonal polynomial of degree at most twelve.
- The radial-graph surface element and outward normal, with Busemann's tangent-plane density (Álvarez Paiva and Thompson, [Volumes on normed and Finsler spaces](https://library.slmath.org/books/Book50/files/02AT.pdf), §§4–6).

The Lean proof derives the actual example's positivity, reciprocal-support derivatives and curvature, normalized central-section denominator and area integrand. It proves an exact piecewise-quadratic upper bound for the integral, with total 25591904209/25600000000. This is a separate certificate from the interval-jet certificate in the note.

Lean's native evaluator checks the 128 rational cell bounds, the exact sum, and a zero coefficient tail. These are the only generated native-evaluation facts in the endpoint's axiom inventory; no mathematical step about this particular example is taken as a hypothesis. The other inputs are the three general geometric facts above. No general result in higher dimensions is claimed by this Lean package.

To reproduce from an environment with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake env python3 verify.py` from this folder. The script uses a clean temporary output directory and checks the endpoint's axiom inventory.
