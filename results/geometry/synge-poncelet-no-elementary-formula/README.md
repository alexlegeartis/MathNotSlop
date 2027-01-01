# No elementary formula for Synge’s Poncelet point (1991)

Note 676. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

In the actual Euclidean incircle-contact iteration, an isosceles triangle with vertices $(1,0)$ and $(-\cos A,\pm\sin A)$, $0<A<\pi$, converges to $(X(A),0)$. The real-analytic coordinate $X$ is differentially transcendental over $\mathbb C(A)$, with no nonzero polynomial differential relation on any nonempty open subinterval. This rules out a uniform elementary formula in the original vertex coordinates for all triangles. It does not exclude arbitrary special functions or assert transcendence of individual numerical values.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Source question: Croft–Falconer–Guy, Problem B25, pp. 77–78](https://doi.org/10.1007/978-1-4612-0963-8), citing Moser–Pach Problem 69 via the 1985 notes
- [Lean files](lean/)
- [Reproduction and exact coverage](https://github.com/alexlegeartis/MathNotSlop/tree/69e8c4e061cf4976c66c55d8de8ab1a60760b77f/results/geometry/synge-poncelet-no-elementary-formula/lean)
- [BibTeX](CITATION.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/90369950cbca301709963b9eab7aee8a7e1c8532/results/geometry/synge-poncelet-no-elementary-formula/note.pdf)

The revised proof replaces the global dyadic-residue summation by a local rational no-coboundary argument, preserving the original precise theorem. The Lean proof verifies the contact geometry, convergence, analytic series, independently proved pole and rational difference obstruction, and all interior real subintervals. Three explicitly typed established mathematical inputs remain: the general additive criterion of Singer in Dreyfus–Hardouin–Roques, change of base and derivation, and differential-algebraic arithmetic. The elementary corollary invokes standard closure and composition rather than a formal grammar.

Earlier abstract Lean proofs of [additive telescoping](https://github.com/michael-haufschild-gib/hgt/blob/91a38b5b3060bbbdaed0a14cd29e50829f94955b/formal/GaloisForLFunctions/HTGeometry/IndefiniteSumDifferentialDependence.lean#L56), [derivation rescaling](https://github.com/michael-haufschild-gib/hgt/blob/4d65554ba48c874fdbbc91c64745bba5a5674191/formal/GaloisForLFunctions/HTGeometry/ScaledDerivationTransfer.lean#L19) and [base extension and differential-field arithmetic](https://github.com/michael-haufschild-gib/hgt/blob/0ba2cfc36d5e0f49b9dd184777e2a0fe71dd0cb0/formal/GaloisForLFunctions/HTGeometry/FiniteDifferentialCircuitBoundary.lean#L50) are credited as related ingredients in different interfaces, not the complete geometric or pole theorem. These sources were not imported or replayed in the present development.
