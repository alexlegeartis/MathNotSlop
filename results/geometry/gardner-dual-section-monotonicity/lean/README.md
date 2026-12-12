# Lean verification: Gardner's central-section counterexample

[`GardnerSection.gardner_counterexample`](Gardner.lean) checks the general inequality in the note, for the explicit radial family
`1 + t * (u₁⁴ - 6*u₁²/(n+4) + 3/((n+2)*(n+4)))`. For every sufficiently small nonzero `t`, the normalized moment in dimension `k` is strictly smaller than in dimension `m` under the displayed numerical condition. The statement includes the smooth, origin-symmetric strictly convex body supplied by the radial construction. Lean checks the condition at `(n,r,m,k)=(5,5,2,3)` and the exact coefficient `-4/40425`.

## Inputs used

- Polar integration for normalized central section volumes, with the measure on each unit subsphere divided by its total mass. See [Gardner, *On the Busemann–Petty problem*, Annals of Mathematics 149 (1999)](https://www2.math.ethz.ch/EMIS/journals/Annals/149_2/gardner.pdf#page=7), the central case of the section formula. `RadialBodyInputs.polarM` and `polarK` identify the resulting integrals with the section volumes of the radial body for small `t`.
- The fourth-harmonic input, [Chen–Li–Wang, Lemma 4.1 and Eqs. (4.6)–(4.8)](https://arxiv.org/html/2604.26828v3#S4), supplies the projected-coordinate moments and the spherical average of the degree-four polynomial on a fixed section. Its Eq. (4.3) gives the full-sphere mean square. Rotation invariance and Fubini identify that mean square with the joint average over a Haar subspace and its unit subsphere. These are the fields `h1`–`h4`, `projectedMoment`, and `sphereSecondAverage`.
- The standard support-function criterion (positive spherical Hessian plus the support-function term) and polarity of smooth positively curved bodies. See [Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd edition](https://doi.org/10.1017/CBO9781139003858), sections on support functions, polarity and curvature. The reciprocal of the positive radial function is smooth and (C^2)-close to 1 for small `t`. `RadialBodyInputs.regular` records this geometric input. The polynomial and the radius are defined explicitly in Lean.
- Taylor's theorem for the ordinary scalar map `u ↦ (1+u)^s` on a compact neighborhood of zero in `(-1,∞)`. The two instances (`s=r` and `s=1/(r*j)`) have the usual coefficients and a uniform cubic remainder, recorded as `PowTaylor`. The finite spherical measures and integrability of the bounded continuous functions are supplied alongside these facts.

Lean proves the radial binomial remainder, computes the mean and squared mean of the projected polynomial from the four raw moments, and obtains the two required normalized moment expansions through integration and two compositions. The strict comparison and its numerical condition are then proved in Lean. In particular, no section-moment expansion or sign comparison is supplied as an input.

## Replay

From this directory, fetch the Mathlib dependency and use the pinned toolchain:

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

The script compiles all modules in a clean temporary directory and checks the printed endpoint axioms. The geometry and scalar Taylor statements are explicit theorem premises.
