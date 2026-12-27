# Sharp decay in the lifted energy problem

This package checks the variational construction in [Theorem 1](../note.tex) in covering coordinates. The input to [`Katz.prescribed_angles`](Katz.lean) is just an integer $n \ge 3$, the $m=\lfloor(n-1)/2\rfloor$ angles in $[0,\pi]$, and $R>0$ satisfying $R\theta_j\le 1$ for each $j$. It constructs the model and proves an exact first variation. No Fourier bound, minimizing curve, holonomy bound, energy derivative or stable value is supplied as an input.

**Scope.** Lean takes the infimum over all nonzero-winding lifts with $C^1$ coordinate functions on the real line, restricted to $[0,1]$, with the sphere constraint there and the specified twisted endpoints. The functions outside the interval do not enter the energy. The squared quantity is the infimum of energies, and the stable quantity is the square root of the infimum of energy divided by winding squared.

The unconditional derivative is for the explicit affine metric expression `tangentLine`. Its coefficient comes from the normal-coordinate warped Ricci formula. [`Katz.tensor_derivative`](Tensor.lean) also proves the derivative for **any** family in a normed space of tensor fields with this initial value and derivative. Its hypotheses specify evaluation by linear functionals bounded by initial squared speed, continuity along lifted paths, the initial metric and Ricci evaluations, and differentiation in norm at zero. [`Katz.variation_derivative`](Variation.lean) alternatively takes a uniform relative first-order expansion on velocities. Neither transfer theorem assumes anything about the time-dependent minimum.

[`Katz.quadratic_estimate`](Quadratic.lean) gives a quantitative version. Suppose the field has two time derivatives on $[0,L]$ when evaluated on each lifted velocity, with the initial metric and derivative above. Assume the absolute value of the second time derivative is at most $C$ times the initial squared speed, with continuity of the metric evaluation along each lift. Then for all sufficiently small $t>0$ the infimum $F(t)$ satisfies

$$
\left|F(t)-\left(1-4t\sum_j\theta_j^2\right)\right|
\le \big(C+(2K+C)^2\big)t^2,\qquad K=(n-2)/R^2+\Theta^2.
$$

Lean derives the uniform remainder by the mean-value theorem twice, integrates it, and bounds the infimum using the fixed pole and the barrier for all curves. The constant can grow as $R$ decreases.

The paper supplies the smooth quotient and the identification of all essential classes via simple connectivity of the sphere, constant-speed reparametrization and stable-homology interpretation, the Levi-Civita and warped-product curvature identities, and short-time Ricci flow existence and smoothness. Lean proves infinite order in the actual product fundamental group and generation after projection to the circle. It does not compute the whole product fundamental group, solve the Ricci flow PDE, prove the general index-form theorem, formalize the Calabi example or establish prize eligibility.

## Crosswalk

| Step | Checked declaration |
| --- | --- |
| Real and complex $C^1$ coordinates, prescribed deck endpoints, $H,V,q$ | [`Model`, `Lift`](Lift.lean) |
| Infinite order by real-cover monodromy and generation on the circle | [`Lift.infinite_order`](Winding.lean), [`Lift.circle_generator`](Generator.lean) |
| Shifted Parseval identity and mode comparison, including both signs of $\pi$ | [`twisted`](Twisted.lean) |
| $V\ge k^2/(1+q)$, $H\ge q$ when $\lvert k\rvert=1$, and $V\ge 1/(1+H)$ for every lift | [`Lift.vertical`, `Lift.horizontal`, `Lift.barrier`](Lift.lean) |
| Exact minimum and equality case, including zero angles | [`initial_minimum`, `Lift.min_iff`, `Lift.coordinates`](Minima.lean) |
| Helices at the largest angle, normalized limit and stable value | [`helix_energy`, `stable_formula`, `gap_limit`](Stable.lean) |
| First and second derivatives of the vertical metric coefficient and trace on projected axes | [`mixed_formula`](Mixed.lean), [`trace_formula`, `Lift.Vric_le`](Trace.lean) |
| Ricci expression bounded by $KH+TV$ and equality on the pole | [`Lift.totalRic_le`, `Lift.pole_totalRic`](Curvature.lean) |
| Positive metric, deck isometry, vanishing warp differential, inverse deck blocks and active Ricci value | [`metric_positive`, `deck_isometry`, `Lift.warp_critical`, `Lift.return_block`, `Lift.active_ric`](Frame.lean) |
| Energy comparison and right derivative of the infimum | [`Lift.support`, `squeeze`, `least_derivative`](Slope.lean) |
| Uniform first-order transfer from velocity or tensor data | [`variation_derivative`](Variation.lean), [`tensor_derivative`](Tensor.lean) |
| Quadratic bound from derivatives in time | [`TimeData`, `quadratic_estimate`](Quadratic.lean) |
| All dimensions, all angles, and maximal decay with arbitrarily small positive gap | [`lifted_realization`, `prescribed_angles`, `extremal_gap`](Katz.lean) |

## Replay

Use Lean **4.33.1** (commit `819816b2e0a3`, Lake 5.0.0) with [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From this directory run

```sh
export MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(awk '/^import Mathlib/ {print $2}' *.lean | sort -u)
lake build
lake env python3 verify.py
```

The last command recompiles all 15 local modules in a temporary directory and checks all nine printed dependency lists. The shorter command `lake env lean Katz.lean` after the build prints them again. The three construction results give

```text
'Katz.lifted_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Katz.prescribed_angles' depends on axioms: [propext, Classical.choice, Quot.sound]
'Katz.extremal_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The verification concerns these mathematical declarations. [Katz's undated page](https://u.cs.biu.ac.il/~katzmik/sgtdirectory/poincare.html) poses a broad challenge and gives no formal award criterion.
