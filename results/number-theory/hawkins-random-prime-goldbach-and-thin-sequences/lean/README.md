# The Hawkins sieve in Lean

The historical assertion is [`Hawkins.chance_news`](Hawkins/Goldbach.lean#L113). Its probability measure and survivor predicate are [defined in this project](Hawkins/Model.lean#L26-L68). It has no additional mathematical hypotheses.

```lean
theorem chance_news : ∀ᵐ ω ∂law, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∃ p q, RandomPrime ω p ∧ RandomPrime ω q ∧ p + q = N
```

The threshold is inside the probability-one event. The proof takes the corollary of an all-integer count, so it actually produces distinct summands even for odd targets. The subject is the [random sieve of Chance News 9.08, item 16](https://chance.dartmouth.edu/chance_news/recent_news/chance_news_9.08.html#item16).

## Reproduce the checks

Use Git, Bash 4 or later, and Lean's `elan` toolchain manager on Linux. From the repository root run

```bash
cd results/number-theory/hawkins-random-prime-goldbach-and-thin-sequences/lean
./verify.sh
```

The [toolchain](lean-toolchain) selects Lean 4.28.0 (commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, Lake `5.0.0-src+7e01a1b`). The [manifest](lake-manifest.json) pins [mathlib v4.28.0](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365) and its dependencies. The first run needs network access and space for mathlib. The [script](verify.sh) fetches cached dependencies for the explicit imports, then runs

```bash
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Hawkins
```

[`Audit.lean`](Audit.lean) prints the statements and runs 21 transitive `#print axioms` checks. Each reports only `[propext, Classical.choice, Quot.sound]`. The final command replays the declarations of the project modules with Lean's own kernel against their imports. One worker limits memory usage. The check uses the pinned mathlib dependencies and does not replay all of mathlib from an empty environment.

## Statement map

All names below belong to the `Hawkins` namespace. A ratio limit equal to one means asymptotic equivalence. All cutoffs are natural numbers and logarithms are natural.

| Claim | Declaration |
|---|---|
| Eventual even representations, with a threshold depending on the realization | [`chance_news`](Hawkins/Goldbach.lean#L113) |
| Eventual representations of all integers with $p<q$ | [`goldbach_all`](Hawkins/Goldbach.lean#L104) |
| Theorem 1. The number of such pairs at $N$ is asymptotic to $N/(2\log^2 N)$ | [`goldbach_count`](Hawkins/Goldbach.lean#L88), [`mem_pairs`](Hawkins/Pairs.lean#L16) |
| Theorem 2. For fixed strictly increasing $t_i\ge3$, count hits asymptotically by $\sum_{i<n}1/\log t_i$ if the sum diverges. If the series converges, eventually no hits occur. | [`thin_divergent`](Hawkins/Thin.lean#L110), [`thin_finite`](Hawkins/Thin.lean#L118) |
| Corollary 3. For integral $P$ of degree $d\ge2$ with leading coefficient $a>0$, the two main terms are $X/(d\log X)$ and $(x/a)^{1/d}/\log x$. | [`polynomial_count`](Hawkins/Polynomials.lean#L123), [`polynomial_values`](Hawkins/Applications.lean#L38) |
| For $a^n+b$ with $a,b\in\mathbb Z$ and $a\ge2$, they are $\log X/\log a$ and $\log\log x/\log a$. | [`exponential_count`](Hawkins/Exponentials.lean#L43), [`exponential_values`](Hawkins/Applications.lean#L46) |
| Both integer families and the all-integer pair asymptotic on one event of probability one | [`rivoal`](Hawkins/Applications.lean#L64) |
| Both polynomial asymptotics simultaneously for rational polynomials integral on positive integers, with $d\ge2$ and $a>0$ | [`IntegerValued`](Hawkins/Rational.lean#L11), [`integer_valued_counts`](Hawkins/Rational.lean#L37) |
| For $d\ge2$ and $a<0$ only finitely many positive arguments give positive values | [`polynomial_negative`](Hawkins/Rational.lean#L64), [`rational_negative`](Hawkins/Rational.lean#L80) |

The first family count [counts arguments](Hawkins/Values.lean#L23) from 1 through $X$ using argument or exponent `i+1`. The second [counts distinct surviving values](Hawkins/Values.lean#L15) at most $x$. Values below 2 never count. [`values_bounds`](Hawkins/Values.lean#L64) controls initial repetitions on a sequence with a strictly increasing tail. In the rational case `IntegerValued` makes the floor in `rationalPolynomial` exact.

Theorem 2 fixes the deterministic sequence **before** taking the probability-one event. Its exceptional set may depend on the sequence. The families in [Rivoal, §4, p. 808](https://www.numdam.org/item/10.5802/jtnb.651.pdf#page=11) are countable, so the quantifiers can be reversed for them.

## How the proof corresponds to the code

1. **Coins and columns.** Index `k` represents $k+2$. Under `law`, columns are independent and `ω j i` spares column `j` with probability $(i+1)/(i+2)$. [`past`](Hawkins/Model.lean#L56) consults only earlier surviving rows. `X k` and `M k` are the note's $I_{k+2}$ and $M_{k+2}$. [`cond_X`](Hawkins/Model.lean#L228) proves the conditional probability $1/M_{k+2}$ from the product measure.
2. **Survival law.** [`second_Z`](Hawkins/Moments.lean#L52) computes the second moment exactly. [`series_ae`](Hawkins/Moments.lean#L105) proves (1) directly on any fixed subsequence. [`mertens_strong`](Hawkins/Growth.lean#L47) proves convergence of `M n ω - log n`. [`prime_number`](Hawkins/Counts.lean#L72) counts the first $n$ candidates, the integers $2,\ldots,n+1$.
3. **Additive estimate.** [`Admissible.fourth`](Hawkins/Deviation.lean#L47) and [`weighted_deviation`](Hawkins/Counts.lean#L51) give the almost-sure error estimate. For target $N=n+3$ the column indices sum to $n-1$. [`weight_known`](Hawkins/Pairs.lean#L26) proves predictability, [`pairs_count`](Hawkins/Pairs.lean#L48) identifies the finite count, and [`compensator_bounds`](Hawkins/Pairs.lean#L78) bounds the sum of conditional means.
4. **Thin sequences.** [`telescoping` and `kronecker`](Hawkins/Weights.lean#L33-L74) normalize the martingale series. [`count_of_mass`](Hawkins/Sequences.lean#L38) handles arbitrary finite prefixes and [`cut_ratio`](Hawkins/Values.lean#L109) converts argument cutoffs to value cutoffs.
