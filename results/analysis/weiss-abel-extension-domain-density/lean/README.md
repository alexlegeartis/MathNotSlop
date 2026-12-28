# Weiss’s 1994 density conjecture in Lean 4

[Weiss, §5, pp. 40–43](https://www.researchgate.net/profile/George-Weiss/publication/227127333_Regular_linear_systems_with_feedback/links/09e4150fa87f0d95fc000000/Regular-linear-systems-with-feedback.pdf#page=18) uses the generator domain $X_1=D(A)$ and a graph-bounded observation $C$. His [conjecture on p. 43](https://www.researchgate.net/profile/George-Weiss/publication/227127333_Regular_linear_systems_with_feedback/links/09e4150fa87f0d95fc000000/Regular-linear-systems-with-feedback.pdf#page=21) concerns the whole supremum in (5.9). The result is affirmative.

- [`Abel.weiss`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel.lean#L29-L39) proves `DenseRange` for the inclusion in the metric of (5.9).
- [`Abel.weiss_eps`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel.lean#L20-L27) spells out the norm estimate, including the real supremum from $a$ through $+\infty$.
- [`Abel.weiss_complex`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel.lean#L59-L77) takes complex-linear time maps, resolvents and observations. Restricting scalars leaves the orbits, real parameters, strong limits and distances unchanged.

## Scope

The state space is an arbitrary real or complex Banach space and the output space can be any normed space over the same field. The semigroup is strongly continuous for nonnegative times. The graph consists exactly of the pairs $(z,Az)$ obtained from the right derivative at zero. The inherited graph norm is $\max(\|z\|,\|Az\|)$. A linear observation bounded for Weiss’s $\|(\beta I-A)z\|$ is bounded for this norm since $\|(\beta I-A)z\|\le (|\beta|+1)\max(\|z\|,\|Az\|)$. Thus the original admissible Hilbert-space observations are covered without needing admissibility.

The hypothesis on the real number $a$ is precisely $[a,\infty)\subset\rho(A)$. For each $s\ge a$, `InResolvent` requires a bounded inverse on the state space and states both inverse identities via the derivative graph. The family below $a$ is arbitrary. The main theorem uses a constant extension there. No resolvent growth, Yosida convergence, generator density, or observation bound uniform in $s$ is assumed.

## Theorem crosswalk

All short names below refer to the indicated files under `Abel`. The resolvent lemmas are in `Abel.C0.Ray`.

| Mathematical step | Checked declarations |
| --- | --- |
| Generator and graph-bounded observation, Weiss pp. 40–41 | [`C0`, `graph`, `j`, `A`, `orbit`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Generator.lean#L21-L59) and [`mem_generator`, `InResolvent`, `ofResolvent`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Domain.lean#L18-L54). The graph-valued inverse has second coordinate $sR_sx-x$. |
| Strong Abel limit (5.8), sup norm (5.9) and the inclusion | [`F`, `domain`, `abelNorm`, `extends_op`, `inclusion`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Observation.lean#L19-L43) and [`bounded`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Observation.lean#L70-L84) prove the supremum is finite. [`groupNorm`, `Space`, `embed`, `dist_eq`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Domain.lean#L59-L108) give a separate normed group so that density uses exactly the prescribed distance. |
| Semigroup estimates | [`damped`, `strong`, `graph_zero`, `graph_strong`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Generator.lean#L77-L173) prove state and graph convergence directly from the right derivative. [`identity`, `local_bound`, `uniform`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Generator.lean#L174-L228) prove uniform boundedness into the graph on the entire ray by compactness and Banach–Steinhaus. |
| Observation estimates (1) | [`difference`, `F_bound`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Observation.lean#L45-L69) and [`two_bounds`, `terms`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Averages.lean#L47-L100) treat arbitrary real $s$, including $s=k$ and negative cutoffs. The signed summand is $(\|F_{e_k}(s)\|-\delta)/k$. |
| Harmonic summation | [`H_top`, `upper_spec`, `farthest`, `harmonic_bound`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Harmonic.lean#L15-L76) show the endpoint exists and bound the sum by successive deletion of a farthest integer. |
| Theorem 1 | [`mean`, `weights`, `mean_bound`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Averages.lean#L21-L45) use $k=i+1$ for $m\le i<n$. [`estimate`, `convergence`](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel/Averages.lean#L104-L161) prove the $11\delta$ bound for every sufficiently large $m$ and **all** $n\ge m$ with $H_n\ge 2H_m$, then convergence for the least such $n$. |

The formalization covers the theorem of the [revised paper](../note.pdf). Its proof uses finite sums. The earlier continuous integral formula and the historical counterexample discussed in Related Work are outside the formalization. Neither is an input. No statement is made for the weak Abel extension or for a subsequence of individual Yosida approximants.

## Reproduce

Use Elan and Git in this directory. The [toolchain](lean-toolchain) selects Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The [manifest](lake-manifest.json) pins mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and records all transitive dependencies.

```sh
test -d .lake/packages/mathlib || git clone --depth 1 --branch v4.33.1 https://github.com/leanprover-community/mathlib4 .lake/packages/mathlib
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' Abel/*.lean | sort -u)
lake build
lake env lean -DwarningAsError=true Abel.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v Abel
```

A clean build of the pinned sources reported `Build completed successfully (2443 jobs).` The entry point passed with warnings treated as errors. Its five `#print axioms` commands reported

```text
'Abel.C0.Ray.convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abel.C0.Ray.dist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abel.weiss_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abel.weiss' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abel.weiss_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Kernel replay exited successfully for `Abel`, `Abel.Averages`, `Abel.Harmonic`, `Abel.Generator`, `Abel.Observation` and `Abel.Domain`. There are no additional axioms or unproved mathematical inputs.

The original research was led by OpenAI Dot. OpenAI Codex (Astra 6.3, Max reasoning) developed and formalized the discrete proof.
