# Jordan’s second question in Lean 4

[`Jordan.jordan_question_two`](https://github.com/alexlegeartis/MathNotSlop/blob/67546ee6e7d8b291d2afa360e4c34d99e7b4a49d/results/number-theory/jordan-odd-gaussian-covering-nonexistence/lean/Jordan.lean#L110-L121)
rules out every finite cover of the Gaussian integers in the sense of
[Jordan (1967), p. 517, Question 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A3FC168C7FB2CDC11FFE4877EDFBE445/S0008414X00054511a.pdf/div-class-title-covering-classes-of-residues-div.pdf#page=4).
[`Jordan.avoiding`](https://github.com/alexlegeartis/MathNotSlop/blob/67546ee6e7d8b291d2afa360e4c34d99e7b4a49d/results/number-theory/jordan-odd-gaussian-covering-nonexistence/lean/Jordan.lean#L73-L108)
provides an uncovered Gaussian integer for every family of odd nonunits
with pairwise nonassociate moduli. The note and this proof use the comparison
of [Dai, Li, Li and Yi, §2.2](https://arxiv.org/pdf/2611.15110v1#page=6).

## Reproduce

Use this directory, Elan and the checked-in manifest. Lean is pinned to
`leanprover/lean4:v4.29.0`, Mathlib to
[`8a178386ffc0f5fef0b77738bb5449d50efeea95`](https://github.com/leanprover-community/mathlib4/tree/8a178386ffc0f5fef0b77738bb5449d50efeea95).
The first command fetches only the Mathlib dependency closure used here.

```sh
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get \
  Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity Mathlib.RingTheory.Ideal.Norm.AbsNorm \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Basic \
  Mathlib.Data.Nat.Prime.Factorial Mathlib.Tactic.IntervalCases Mathlib.Tactic.FinCases \
  Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring Mathlib.Tactic.NormNum
lake build
lake env lean Jordan.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Jordan
```

The build entry point is [Jordan.lean](Jordan.lean). Both declarations report

```text
'Jordan.avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jordan.jordan_question_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The last command replays all 14 project modules against their imports using
Lean’s kernel. The closed arithmetic tests use `decide +kernel`. The optional
`python3 ../verify.py` checks the same integer bounds with trial division
independently of the Lean sieve. No Python output enters the proof.

## How the note maps to the proof

| Part of the [proof](../proof.md) | Lean declarations in `Jordan` |
| --- | --- |
| Gaussian problem | [Jordan.lean](Jordan.lean) constructs the coordinate set from normalized factors of principal ideals. `avoid_factored` applies the ideal Chinese remainder theorem. The Gaussian pair `⟨1,1⟩` is $1+i$, `.norm` is squared absolute value, and `m i ∣ z - a i` is congruence. |
| Norms and uniform sampling | [Gaussian](Jordan/Gaussian.lean) proves `norm_principal` by a determinant, `odd_norm` by parity and `prime_shape` by factoring a rational integer. [Uniform](Jordan/Uniform.lean) proves `residues` by counting fibers. [NormCounts](Jordan/NormCounts.lean) proves `norm_count`, including split multiplicity and inert squares. |
| Conditional comparison | [Law](Jordan/Law.lean) proves `stopLoss` for arbitrary finite weighted families. [Distort](Jordan/Distort.lean) proves `distort` on a fiber. [Boxes](Jordan/Boxes.lean) gives `Safe`, `split_cap` and `price_cap`. [Step](Jordan/Step.lean) proves `Boxes.Safe.step` including the conditional comparison. |
| Products and charges | [Geometric](Jordan/Geometric.lean) constructs a finite law with the required tails and bounds its first two moments. [Bounds](Jordan/Bounds.lean) proves `charge_eq`, `charge_square` and the rounding inequalities. [Distribution](Jordan/Distribution.lean) proves the recursion for small values and both state transitions. |
| Rational certificate | [Certificate](Jordan/Certificate.lean) defines the integer recursions. `first_certificate`, `second_certificate` and `period_certificate` check the numbers. [Tail](Jordan/Tail.lean) proves `charge_reserve` and `coarse_end`. [Schedule](Jordan/Schedule.lean) proves `Boxes.beyond` and `Boxes.uncovered` without any upper bound on the last norm. |

The elementary estimate in this revision is below $0.973$. The previous
version’s $0.823$ estimate used a different analytic tail. This formalization
proves the full nonexistence theorem with the elementary estimate.

Formalization and revision by OpenAI Codex.
