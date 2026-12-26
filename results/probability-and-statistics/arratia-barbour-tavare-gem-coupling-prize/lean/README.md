# Age-ordered cycles and GEM in Lean 4

[Alexey Kravatskiy’s note](../note.tex) gives a counterexample to the
[2006 conjecture, §1.1, p. 4](https://user.math.uzh.ch/barbour/pub/Barbour/ABT_ThreeCouplings.pdf#page=4)
of Arratia, Barbour and Tavaré (ABT).
[ABT.lean](ABT.lean) states the problem as `ABT.Conjecture`.
`ABT.counterexample` gives the marginals, integrability, and the bound

$$
\limsup_{n\to\infty} d_{\rm GEM}(n)/\log n
\le \mathbb E|Q| - 10^{-19}/32.
$$

`ABT.refutation` proves the negation of the conjecture. Both theorems are
unconditional. The file prints the axiom dependencies, which are the standard
`propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce

From this directory with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean ABT.lean
```

The toolchain is Lean 4.29.0. The manifest pins mathlib at
`8a178386ffc0f5fef0b77738bb5449d50efeea95` and records its dependencies.
The final command rechecks the public statements and prints their dependencies.

## Representation

The input `Ω` is an infinite product of independent uniform pairs on
$[0,1)^2$. Pair number $i$, starting at zero, supplies uniforms for steps
$2i+1$ and $2i+2$. The output stores these same consecutive indices in a
pair, so `l1` adds the two absolute values before summing over pairs.
`scheme false` is ABT (5.2)–(5.3), `scheme true` is the exchange, and both
use the same `gem` from (5.4) for every $n$. The half-open intervals give
each boundary a unique convention.

`Coupled` requires the GEM pushforward and equality with normalized counting
over actual permutations for every measurable test of the entire discrete
sequence bounded in absolute value by one. This includes all measurable-set
indicators. The conjecture quantifies over probability spaces and allows a
different GEM sample for each $n$.

## Proof guide

| Step | Checked declarations in namespace `ABT` |
| --- | --- |
| Uniform permutations in age order | [Permutation](ABT/Permutation.lean) defines `age`. Contract the edge $0\to j$ by deleting $j$ in increasing label order. `contract_eq` gives the resulting permutation. A fixed point contributes a singleton, otherwise contraction removes one vertex from the first cycle. `first_cycle` proves the uniform residual identity by counting. [AgeLaw](ABT/AgeLaw.lean) proves `permutation_law`. |
| §2, fresh uniforms and cells | [Tape](ABT/Tape.lean) proves `prepend_preserving` and `fold_tape`. [Uniform](ABT/Uniform.lean) proves the change of variables `splitU`, the exact `mass_band`, and `mean_err`. |
| §2, exchange | [Cells](ABT/Cells.lean) defines `A`, `B`, `mid` and proves `weights`, `excl`, `mid_bounds`. [Exchange](ABT/Exchange.lean) proves `disjA`, `disjB` and `pair_law` for every fixed start, hence for every history before a fresh block. [Law](ABT/Law.lean) lifts this to the infinite pushforward `discrete_marginal`. |
| §3, savings | [Gain](ABT/Gain.lean) proves `saved_A`, `saved_B`, `saving_nn` and `mean_saving`. The A rectangles alone have mass at least $1.6\cdot10^{-9}$ by `mass_A`, sufficient for $\gamma=10^{-10}$. |
| §4, frequency | [Frequency](ABT/Frequency.lean) proves `good_frequency`, `drift_pair`, `mean_finish`. [Potential](ABT/Potential.lean) proves `potential_step`. [Improvement](ABT/Improvement.lean) integrates the estimate in `count_lower` and `eventually_count`. |
| §4, expectations | [Value](ABT/Value.lean) proves `term_sum`, `int_total`, `value_step`. [Coupling](ABT/Coupling.lean) proves `l1_eq`, `distance_bounded`, `integrable_distance`. [Mass](ABT/Mass.lean) proves `endpoints`, `cycles_mass` and `gem_mass`. [Improvement](ABT/Improvement.lean) proves `cumulative` and `log_gain`. |
| §4, conclusion | [Conclusion](ABT/Conclusion.lean) isolates the implication `improvement_of_ABT51` from the limit on page 4. [Limit](ABT/Limit.lean) proves that input as `natural_limit`. [ABT.lean](ABT.lean) applies the implication. |

### A shorter frequency argument

Let $H_m$ denote the harmonic number. The mean of $H_{\lfloor mU\rfloor}$
is exactly $H_m-1$ for $m>0$. The expected error after two steps is at most
$e/4+3/4$. When $m\ge10^8$ and $e\le4$, take an even
$k\in[m/1000,m/500]$, $l\in[k/4,k/2]$, and fractional parts in
$[0,.008)$ and $[.99,.999)$. These fixed intervals yield a good endpoint
with probability at least $\eta=10^{-9}$.

The expected number of good starts, including the present one, dominates

$$
\mathbf 1_{\rm good}+\frac{\eta}{4}(H_m-H_{10^8}-2e).
$$

Induct on the integer residual. Below the cutoff the correction is nonpositive.
Above it, the two drift bounds and the good-endpoint probability give the
induction step. This counts all blocks directly. It yields the stated gain
without a concentration estimate or independence of the savings.

### Direct proof of the ABT input

[Constant](ABT/Constant.lean) defines `Q` by [ABT (5.12)](https://user.math.uzh.ch/barbour/pub/Barbour/ABT_ThreeCouplings.pdf#page=13)
and proves almost sure summability and integrability. With independent uniforms
$U,V$, the stationary error satisfies $Y\overset{d}{=} UY+V$ with the copy on the
right independent of the pair. Its mean is one.

[Bias](ABT/Bias.lean) takes the value $B_t(x)$ of $t$ ideal affine steps
starting at $x$, charging the absolute change at each step and the final
error at the end. Each $B_t$ is 1-Lipschitz. The increment $B_{t+1}-B_t$
has Lipschitz constant at most $r_t=2(1/2)^t$.
[Stationary](ABT/Stationary.lean) proves that its stationary mean is exactly
$\mathbb E|Q|$ by reflecting the first uniform.

[Rounding](ABT/Rounding.lean) couples two uniforms in the same integer cell,
bounding the discrepancy of one step with continuation $B_t$ by $2x/m$.
[Comparison](ABT/Comparison.lean) uses the drift of $H_m+x$ to absorb this
and the increment error. For fixed $t$ and $M>2/r_t$, `compare` gives

$$
\left|D_{\rm natural}(m,x)-B_t(x)-H_m\mathbb E|Q|\right|
\le 2M+2t+H_M\mathbb E|Q|+4r_t(H_m+x).
$$

Set $x=0$, divide by $\log m$, then let $t$ grow.
This proves the full natural-cost limit in [ABT Theorem 5.1](https://user.math.uzh.ch/barbour/pub/Barbour/ABT_ThreeCouplings.pdf#page=12).

Lean formalization and the alternative drift and limit arguments by OpenAI Codex.
