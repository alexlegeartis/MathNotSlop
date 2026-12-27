# Porod–Rosenthal in Lean 4

[The March 1994 prize sheet](https://probability.ca/jeff/ftpdir/open.pdf)
asks when a series over strictly increasing **integer** labels converges.
[PorodRosenthal.lean](PorodRosenthal.lean) proves the two implications,
including divergence at equality. For integers $N\ge 2$, $0\le 2a\le N-1$
and $k\ge 0$, `PorodRosenthal.prize_iff` gives

$$
\operatorname{Summable}(\mathrm{prizeTerm}_{N,a,k})
\iff N^2 < 2k(2a+1)\quad\text{and}\quad N\le k.
$$

The input in [Prize.lean](PorodRosenthal/Prize.lean) uses both products
in the printed denominator, the sign $(-1)^{i+1}$ for zero-based $i$,
a sum restricted to $\lambda_i\le a$, and the **signed** coefficient raised to
the natural power $2k$. The top binomial index is calculated in $\mathbb Z$
before conversion to $\mathbb N$. The endpoint is handled separately before
any binomial is evaluated.

## Reproduce

Run from this directory with Elan. The toolchain is Lean 4.29.0
(`98dc76e3c0a9b856c9b98726b713fb04fab16740`). The manifest pins Mathlib to
[`8a178386`](https://github.com/leanprover-community/mathlib4/tree/8a178386ffc0f5fef0b77738bb5449d50efeea95).
The [Mathlib cache instructions](https://leanprover-community.github.io/blog/posts/modernizing-the-mathlib-cache-infrastructure/)
recommend the URL below for this release.

```sh
export MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4
lake exe cache get Mathlib.Analysis.PSeries Mathlib.Data.Nat.Choose.Basic \
  Mathlib.Data.Finset.Powerset Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.LinearCombination Mathlib.Tactic.GCongr \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build
lake env lean PorodRosenthal.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose PorodRosenthal
```

The entry point prints the axiom dependencies. The final command replays
the project modules against their imports. The following two lines are
representative of all ten outputs.

```text
'PorodRosenthal.prize_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PorodRosenthal.angularSeries_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof guide

All declarations below are in the namespace `PorodRosenthal`.

| Mathematical step | Checked declarations |
| --- | --- |
| Translate all labels and account for the common sign and squared Vandermonde | [Prize](PorodRosenthal/Prize.lean) · `center_kernel`, `center_coefficient`, `center_weight`, `prizeTerm_eq` |
| Uniform bound with any prescribed set of $N-d$ radii, including $d=0$ | [Basic](PorodRosenthal/Basic.lean) · `dd_erase`, `dd_diff`, `step_bound`, `kernel_bound` |
| Largest radii control the Vandermonde with room for a convergent product of series | [Upper](PorodRosenthal/Upper.lean) · `weight_comparison`, `product_summable`, `converges` |
| Two finite families escaping every finite set | [Lower](PorodRosenthal/Lower.lean) · `blocks`, `bands_diverge`, `far_diverge`, `centered_iff` |
| Simple fractions on the half-integer lattice | [OddKernel](PorodRosenthal/OddKernel.lean) · `dd_pole`, `Half.hasSum_piece`, `Half.piece_side` |
| Both finite-difference primitives | [Differences](PorodRosenthal/Differences.lean) · `even_primitive`, `Half.H_step`, `Half.odd_primitive` |
| Odd angular powers and their sharp lower bounds | [OddUpper](PorodRosenthal/OddUpper.lean) · `Half.oddKernel_bound`, `Half.odd_converges` and [OddLower](PorodRosenthal/OddLower.lean) · `Half.positive_expansion`, `Half.odd_iff` |
| Original statement and companion numerical criterion | [Entry point](PorodRosenthal.lean) · `prize_iff`, `absolute_iff`, `least_steps`, `angularSeries_iff` |

## Scope

At $2a=N-1$, `.extract` selects exactly $\lambda_i=a$. With `.vanish`,
`negative_index_zero` proves that each summand is zero when $k>0$.
`negative_index_summable` then proves summability. The conventions agree in
the ordinary range by `ordinary_range`. For $N=1$, `dimension_one` covers
positive integer times under extraction.

For every integer $0\le b<N$, `angularSeries_iff` treats the explicit
divided-difference series of the [companion problem](https://probability.ca/jeff/ftpdir/L2.pdf),
with real absolute powers and $N\ge2$. It uses centered integer nodes
$z=\lambda-\lceil b/2\rceil$, so the half-integer argument is $z+1/2$
when $b$ is odd. The passage to convolution on the group via Weyl characters,
angular integration and Peter–Weyl is proved in the [paper](../note.pdf)
and lies outside the Lean declarations.
