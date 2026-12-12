# Lean verification: Schneider’s higher-order difference body in dimension three

[SchneiderThree.schneider_three](Main.lean) checks the main [theorem](../solution.md): for every integer (m≥ 2), the normalized Lebesgue volume of the higher-order difference body of a three-dimensional convex body is at least `(m+1) + 3m(m+1) + (9π²/16) binom(m+1,3)`. Equality holds precisely for ellipsoids. Blaschke symmetrization cannot increase the ratio and decreases it strictly for bodies without a center of symmetry.

The endpoint defines the difference body as a set in `Fin m → Fin 3 → ℝ`, and the normalized volume uses Mathlib's Lebesgue measure. The ellipsoid predicate is an invertible affine image of the Euclidean unit ball.

## External inputs

* [Schneider, *Mixed Functionals of Convex Bodies* (2000)](https://doi.org/10.1007/s004540010054), equations (2), (30)–(32) and pp. 536–537: the translative volume polynomial at unit dilations, deletion of a degree-three factor, the ordinary mixed-volume coefficients and the degree-((2,2,2)) coefficient. `SchneiderInputs` supplies these per-pattern coefficients before summation. The even-measure formula is Weil's identity in (31).
* [Kotrbatý and Wannerer, Theorem 1.4](https://arxiv.org/abs/2011.10248): the two-tuple instance of mixed Alexandrov–Fenchel with tested tuples ((K,K)) and ((C,C)) and fixed tuple ((C,C)), where (C) is the Blaschke symmetral. Their mixed volume agrees with Schneider's coefficient up to the common factor 90, using difference coordinates on the diagonal quotient; see [Chen et al., equation (5.3)](https://www.researchgate.net/publication/411808818_PETTY%27S_CONJECTURED_PROJECTION_INEQUALITY_IN_DIMENSION_THREE). The input also supplies the symmetry, reflection and even-part identities of the surface-area trilinear form.
* [Chen, Feng, Li, Xi and Xu, Theorem 1.1 and §2](https://www.researchgate.net/publication/411808818_PETTY%27S_CONJECTURED_PROJECTION_INEQUALITY_IN_DIMENSION_THREE): the three-dimensional Petty projection inequality with ellipsoid equality, the common projection body of (K) and its Blaschke symmetral, and the volume comparison with its strictness criterion. The ordinary Minkowski inequality and the mixed-volume identity for centrally symmetric bodies are also supplied.

The checked steps include the cone inequality from the mixed Alexandrov–Fenchel input, the exact classification and multiplicity of the three deficit partitions, the all-order volume formula, ellipsoid attainment, and the strict comparison. This uses the note's alternative mixed Alexandrov–Fenchel proof of the cone inequality.

## Replay

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

Lean 4.33.1 with the Mathlib revision in `lakefile.toml`. The endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`; the geometric inputs above are explicit parameters.
