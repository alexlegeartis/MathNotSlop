# The 2009 stochastic Weiss conjecture in Lean

[Weiss.lean](Weiss.lean) proves `Weiss.original_counterexample` for the real
Hilbert space `H = ℓ²(ℕ, ℝ)`. Lean index `i` denotes paper coordinate
$n=i+1$. The example satisfies [Conjecture 5.3(c), printed p. 789](https://files.ele-math.com/articles/oam-06-50.pdf#page=23)
and violates both (b) and (a). It also fails the distinct dyadic condition
in [Abreu–Haak–van Neerven, Theorem 1.1(d), equation (1.2)](https://arxiv.org/pdf/1206.3656#page=2).
The main declaration has no hypotheses.

## Reproduce

From this directory with Elan installed, run

```sh
lake exe cache get $(sed -n 's/^public import \(Mathlib\..*\)$/\1/p' Weiss/*.lean | sort -u)
lake build
lake env lean Weiss.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v Weiss
```

The first command requests the mathlib cache for just the imports used here.
`lake exe cache get` also works if you want the full cache. The last command
replays the compiled project declarations in Lean's kernel.

Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
[The manifest](lake-manifest.json) pins mathlib 4.37.1 at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and records its dependencies.
The entry point prints

```text
'Weiss.original_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Weiss.dyadic_gaussian_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What Lean checks

The two structures `DriftFacts` and `NoiseFacts` in the entry point collect
proved conclusions. Their fields are visible there in full.

| Step | Declarations in namespace `Weiss` |
| --- | --- |
| Example | [Sequence](Weiss/Sequence.lean) defines the weights `a`, vector `b`, and bounded operators `L`, `B`. [Operators](Weiss/Operators.lean) proves strict positivity, injectivity and dense range. `trace_B` sums the positive diagonal in every Hilbert basis and `HS_B` checks square summability of the columns. |
| Sectoriality and calculus | [Hypotheses](Weiss/Hypotheses.lean) proves `cotype_two` by averaging over all sign choices and `sectorial` by two inverse identities with a uniform bound outside each sector. The spectral calculus `calculus` is a contractive unital algebra homomorphism on all bounded sequences, acting by pointwise multiplication. `coordinate_symbol` identifies the drift and `holomorphic_bound` restricts the calculus to sector functions by $f\mapsto(f(a_n))_n$. |
| (c) | [Gaussian](Weiss/Gaussian.lean) proves `gaussian_series_iff` from independence and the Gaussian moments in Bochner $L^2$. [Resolvent](Weiss/Resolvent.lean) proves `resolvent`, the telescoping bound `q_bound`, and `uniform` over the entire nonzero closed right half-plane. The input basis is real, with complexified output for complex frequencies. Each term may use a different frequency. |
| Failure of (b) | [Operators](Weiss/Operators.lean) proves `range_obstruction` for the first column. [Identification](Weiss/Identification.lean) proves uniqueness of the positive root, `no_half`, noncommutation and restriction to every sector. The graph condition $L^{1/2}C=B$ avoids assigning fictitious values to an unbounded inverse. |
| Finite-time equation | [WhiteNoise](Weiss/WhiteNoise.lean) constructs an isonormal process from independent standard normals. [Dynamics](Weiss/Dynamics.lean) differentiates the operator exponential, identifies `row_adjoint` and proves the finite-time square bound. [Convolution](Weiss/Convolution.lean) proves `mild_exists`, `finite_time` and the transition characteristic function. [Identification](Weiss/Identification.lean) proves fixed-time uniqueness in $L^2$. |
| Failure of (a) | [Stationary](Weiss/Stationary.lean) proves `test_expectation` by dominated convergence and `stationary_loss` at time $1/a_n$. Their contradiction is `no_invariant`, for arbitrary Borel probability laws on the full space. |
| Strengthening and comparison | [Compact](Weiss/Compact.lean) realizes each operator by its sequence of columns and proves `compact_HS`. [Dyadic](Weiss/Dyadic.lean) proves both limits `ends`, harmonic divergence `dyadic_fails` and failure of the operator-valued Gaussian series in $L^2$, `dyadic_gaussian_fails`. |

## Stochastic conventions and scope

For deterministic integrands the cylindrical Wiener integral is the
isonormal linear isometry on $K=L^2(\mathbb R;H)$. Its characteristic
function is specified on every input, hence on every finite linear
combination. All times and rows use one such process. The kernels are zero
outside $[0,t]$ and equal $(S(t-u)B)^*e_n$ inside. `Mild` requires the
coordinates of an actual $H$-valued Bochner random variable to be these
integrals. `evolve` pushes forward the product of the initial and noise
laws under $(x,\omega)\mapsto S(t)x+Y(t,\omega)$. `Invariant` requires
equality of this law with the initial probability for every nonnegative time.
The proof needs neither a moment assumption on that probability nor a
general invariant-measure theorem.

The development uses the diagonal spectral calculus and deterministic
Wiener integrals directly. It does not develop a general sectorial contour
calculus or a pathwise Itô theory. The general rank-one shell classification
and growth asymptotic in the [note](../note.tex) are separate paper results.
The code tests the counterexample against the 2013 condition without
formalizing the 2013 equivalence theorem.

Formalization and revised proof by OpenAI Codex, building on the example
in Alexey Kravatskiy’s note.
