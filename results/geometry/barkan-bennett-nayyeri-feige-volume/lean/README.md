# Lean formalization of Note 864

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Geometry, Projection, Bounds, Supremum, AffineDet, Chains, AugBounds, Centroid, RegularSimplex, StarMetric, StarVolumes, Extension, StarConclusions, GeneralMetric, HilbertTarget, InjectiveMix, OrientedBoundary, Attainment, Final, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The actual volume is the square root of the Gram determinant of the simplex edge vectors divided by $d!$. The formal development uses actual metric spaces, contractions and Hilbert targets. The projection from arbitrary real Hilbert space onto a finite-dimensional edge span and the embedding of this span into $\ell_2$ are proved internally. Repeated tuples, all real oriented-chain coefficients and both domains of the contractions are covered.

In namespace `BBN`:

- `source_ambient_isStrong`, `source_ambient_injective_isStrong`: nonnegativity, symmetry, zero exactly on repeated entries, and all real-chain inequalities with oriented boundary equality. The injective case uses equality of suprema, not attainment among injections.
- `source_intrinsic_weak_failure`: the actual star example for every $k=d+1\ge3$.
- `star_ratio`, `star_global_AV`, `star_replacement_IV`: exact star volumes with optimality and explicit attaining configurations; the finite metric structure is proved.
- `source_arity_two`: both conventions equal the original distance.
- `L2AV_maximum`: actual attainment for ordinary contractions.
- `source_extension_comparison`: both inequalities for an isometric one-point extension with exhaustive range-or-new-point cover, using the precise established typed premise `GrunbaumPrior`.
- `source_sharp_extension`: every smaller constant fails, by a genuine one-point extension of the star leaves. This does not depend on the premise.

## The single external theorem premise

`GrunbaumPrior` in `Extension.lean` is exactly the finite-family consequence of Branko Grünbaum, [On some covering and intersection properties in Minkowski spaces](https://msp.org/pjm/1959/9-2/pjm-v9-n2-p12-p.pdf), Pacific J. Math. 9(2):487–494, 1959, Definition 1 (p. 487), Theorem 3 (p. 493). For natural $d>0$ and $m\ge0$, points $p_i\in\mathbb R^d$ and nonnegative radii $r_i$ satisfying $\|p_i-p_j\|\le r_i+r_j$, there is $w\in\mathbb R^d$ with $\|w-p_i\|\le Lr_i$ for all $i$, where $L=\sqrt{2d/(d+1)}$. The finite closed-ball form follows from exact attainment (Definition 1, note (ii)) or compactness after inflating positive radii slightly. If some radius is zero, its center is in every ball by the pairwise inequalities; $m=0$ is vacuous. The theorem is cited as an external premise, not asserted to have been formalized. All downstream steps of the upper comparison are kernel-checked.
