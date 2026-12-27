# Sharp decay for the infimum of lifted lengths

This package checks the variational construction in [Theorem 1](../note.tex) in covering coordinates. The input to [`Katz.prescribed_angles`](Katz.lean) is just an integer $n \ge 3$, the $m=\lfloor(n-1)/2\rfloor$ angles in $[0,\pi]$, and $R>0$ satisfying $R\theta_j\le 1$ for each $j$. It constructs the model and proves an exact first variation. No Fourier bound, minimizing curve, holonomy bound, energy derivative or stable value is supplied as an input.

**Scope.** Lean takes the infimum over all nonzero-winding lifts with $C^1$ coordinate functions on the real line, restricted to $[0,1]$, with the sphere constraint there and the specified twisted endpoints. Only values on this interval enter the integrals. The function `sys` is the infimum of **lengths**. Lean proves that its square equals the infimum of energies and that `stable` equals the infimum of length per absolute winding. Reparametrizing with speed plus $\varepsilon$ covers competitors that stop.

In particular [`Katz.sharp_length_bound`](Latitude.lean) proves that every lifted loop of length $L$ and spherical length $P$ satisfies

$$
L^2\ge 1+\frac{P^4}{1+P^2}.
$$

For each $0\le P\le R\Theta$ a latitude in a plane of maximal angle realizes equality. [`Katz.length_realization`](Katz.lean) proves attainment at the pole and rigidity of the horizontal coordinates of every length minimizer.

The unconditional derivative of the squared length infimum is for the explicit affine metric expression `tangentLine`. Its coefficient comes from the normal-coordinate warped Ricci formula. [`Katz.tensor_derivative`](Tensor.lean) also proves the energy-infimum derivative for any family in a normed space of tensor fields with this initial value and derivative. Its hypotheses specify evaluation by linear functionals bounded by initial squared speed, continuity along lifted paths, the initial metric and Ricci evaluations, and differentiation in norm at zero. [`Katz.variation_derivative`](Variation.lean) alternatively takes a uniform relative first-order expansion on velocities. [`Katz.length_derivative`](Systole.lean) transfers the calculation to lengths, given `SpeedForm` at zero and for all small positive times. This asks for continuity along lifts, nonnegativity and homogeneity of degree two in velocity. Lean checks those conditions for `tangentLine`. None of the transfer theorems assumes anything about the moving minimum.

[`Katz.quadratic_estimate`](Quadratic.lean) gives a quantitative version. Suppose the field has two time derivatives on $[0,L]$ when evaluated on each lifted velocity, with the initial metric and derivative above. Assume the absolute value of the second time derivative is at most $C$ times the initial squared speed, with continuity of the metric evaluation along each lift. Then for all sufficiently small $t>0$ the energy infimum $F(t)$ satisfies

$$
\left|F(t)-\left(1-4t\sum_j\theta_j^2\right)\right|
\le \big(C+(2K+C)^2\big)t^2,\qquad K=(n-2)/R^2+\Theta^2.
$$

Lean derives the uniform remainder by the mean-value theorem twice, integrates it, and bounds the infimum using the fixed pole and the barrier for all curves. [`Katz.length_quadratic`](Systole.lean) gives the same result for the square of the length infimum for `SpeedForm` families. The constant can grow as $R$ decreases.

The paper supplies the smooth quotient and the identification of all essential classes via simple connectivity of the sphere, the identification of the lifted infima with the intrinsic and stable-homology systoles, the Levi-Civita and warped-product curvature identities, and short-time Ricci flow existence and smoothness. Lean proves infinite order in the actual product fundamental group and generation after projection to the circle. It does not compute the whole product fundamental group, solve the Ricci flow PDE, prove the general index-form theorem, formalize the Calabi example or establish prize eligibility.

## Crosswalk

| Step | Checked declaration |
| --- | --- |
| Real and complex $C^1$ coordinates, prescribed deck endpoints, $H,V,q$ | [`Model`, `Lift`](Lift.lean) |
| Infinite order by real-cover monodromy and generation on the circle | [`Lift.infinite_order`](Winding.lean), [`Lift.circle_generator`](Generator.lean) |
| Shifted Parseval identity and mode comparison, including both signs of $\pi$ | [`twisted`](Twisted.lean) |
| $V\ge k^2/(1+q)$, $H\ge q$ when $\lvert k\rvert=1$, and $V\ge 1/(1+H)$ for every lift | [`Lift.vertical`, `Lift.horizontal`, `Lift.barrier`](Lift.lean) |
| Exact minimum and equality case, including zero angles | [`initial_minimum`, `Lift.min_iff`, `Lift.coordinates`](Minima.lean) |
| Regularized arclength parameter, lengths and weighted energy infima | [`regular_clock`](Clock.lean), [`reparam_energy`, `weighted_length`, `sys_sq`](Length.lean) |
| Sharp length inequality and its equality examples | [`Lift.length_deficit`, `Lift.shortest`](Shortest.lean), [`sharp_length_bound`](Latitude.lean) |
| Initial and normalized lengths, first variation and quantitative bound for squared lengths | [`initial_length`, `normalized_length`, `length_line`, `length_derivative`, `length_quadratic`](Systole.lean) |
| Helices at the largest angle, normalized limit and stable value | [`helix_energy`, `stable_formula`, `gap_limit`](Stable.lean) |
| First and second derivatives of the vertical metric coefficient and trace on projected axes | [`mixed_formula`](Mixed.lean), [`trace_formula`, `Lift.Vric_le`](Trace.lean) |
| Ricci expression bounded by $KH+TV$ and equality on the pole | [`Lift.totalRic_le`, `Lift.pole_totalRic`](Curvature.lean) |
| Positive metric, deck isometry, vanishing warp differential, inverse deck blocks and active Ricci value | [`metric_positive`, `deck_isometry`, `Lift.warp_critical`, `Lift.return_block`, `Lift.active_ric`](Frame.lean) |
| Energy comparison and right derivative of the infimum | [`Lift.support`, `squeeze`, `least_derivative`](Slope.lean) |
| Uniform first-order transfer from velocity or tensor data | [`variation_derivative`](Variation.lean), [`tensor_derivative`](Tensor.lean) |
| Quadratic bound from derivatives in time | [`TimeData`, `quadratic_estimate`](Quadratic.lean) |
| All dimensions, all angles, and maximal decay with arbitrarily small positive gap | [`length_realization`, `lifted_realization`, `prescribed_angles`, `extremal_gap`](Katz.lean) |

## Replay

Use Lean **4.33.1** (commit `819816b2e0a3`, Lake 5.0.0) with [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From this directory run

```sh
export MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(awk '/^import Mathlib/ {print $2}' *.lean | sort -u)
lake build
lake env python3 verify.py
```

The last command recompiles all 20 local modules in a temporary directory and checks all 14 printed dependency lists. The shorter command `lake env lean Katz.lean` after the build prints them again. The construction and sharp length results give

```text
'Katz.length_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Katz.sharp_length_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Katz.lifted_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Katz.prescribed_angles' depends on axioms: [propext, Classical.choice, Quot.sound]
'Katz.extremal_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The verification concerns these mathematical declarations. [Katz's undated page](https://u.cs.biu.ac.il/~katzmik/sgtdirectory/poincare.html) poses a broad challenge and gives no formal award criterion.
