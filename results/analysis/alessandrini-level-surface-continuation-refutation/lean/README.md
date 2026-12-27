# Alessandrini’s Problem 3.1 in Lean

[Alessandrini.counterexample](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L293-L296) proves, without hypotheses, that a coefficient field and two solutions satisfy all the fields of [Counterexample](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L61-L74). These include a point of the connected zero curve where the second solution does not vanish. A single example in dimension two decides [Problem 3.1, pp. 592–593](https://rendiconti.dmi.units.it/volumi/52/031.pdf#page=3).

[Alessandrini.counterexample_small](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L279-L290) gives the same conclusion with $A-I$ compactly supported and every derivative of order $0$ through $k$ bounded pointwise by any prescribed $\delta>0$. Here $k$ is any natural number. The finite-order estimates use operator norms for the Fréchet derivatives with maximum norms on points and matrix entries. Equations (3) and (4) use the Euclidean vector norm and (4) uses the Frobenius matrix norm.

## Reproduce

With Elan installed, run these commands in this directory. The first line saves downloading mathlib’s full Git history on a fresh checkout. The next line uses the [Lean community cache](https://leanprover-community.github.io/blog/posts/modernizing-the-mathlib-cache-infrastructure/) for the imports of the entry point.

```sh
test -d .lake/packages/mathlib || git clone --depth 1 --branch v4.33.1 https://github.com/leanprover-community/mathlib4 .lake/packages/mathlib
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' Alessandrini.lean)
lake build
lake env lean -DwarningAsError=true Alessandrini.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v Alessandrini
```

The [toolchain](lean-toolchain) selects Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The [manifest](lake-manifest.json) pins mathlib 4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474` and records its dependencies. The last command replays the compiled project module. The two `#print axioms` commands in [Alessandrini.lean](Alessandrini.lean) report

```text
'Alessandrini.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Alessandrini.counterexample_small' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To rebuild and check the PDF, run the following from the root of a checkout with the full main branch history, TeX Live, BibTeX and Poppler.

```sh
python3 tools/build_note.py results/analysis/alessandrini-level-surface-continuation-refutation/note.tex
```

## Theorem crosswalk

All declarations are in namespace `Alessandrini`. The fields of `Coefficients`, `Solution` and `Counterexample` are **proved conclusions**.

| Source requirement | Lean statement and proof |
| --- | --- |
| Connected open domain, $n\ge 2$ | [`Point`, `Ω`, `S`, `patch`](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L28-L34) specify $\mathbb R^2$, $(-1,1)^2$, $(-1,1)\times\{0\}$ and its part with $x<0$. The fields `domain_open` and `domain_connected` certify the domain. |
| Symmetry and global regularity | [`cutoff`, `g`, `B`, `A`](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L78-L116) implement the smooth one-sided exponential and the cutoff of the entire perturbation. `smooth_B`, `compact_B` and `symmetric_A` give the coefficient construction. |
| Uniform ellipticity (3) and Lipschitz bound (4) | [`ellipticity`, `lipschitz_euclidean`, `coefficients`](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L118-L172) give $K=2$ and some $E>0$ for all points in the plane. [`small_scale`](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L175-L191) provides a positive scale that controls the entries and all derivatives through order $k$. |
| Same equation (2) for both functions | [`grad` and `div`](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L36-L48) use ordinary coordinate derivatives. [`grad_w` and `equation_w`](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L196-L230) differentiate the actual matrix-vector flux for $w=(mx+b)y+2m\varepsilon g(x)$. Equality with the uncut formula holds in a neighborhood of each point of $\Omega$. |
| Smooth, nonconstant, noncritical solutions | [`solution_w`](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L232-L243) uses $mx+b>0$. [`example_of_scale`](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L247-L275) takes $(m,b)=(0,1)$ and $(1,2)$ for $u$ and $v$. |
| Connected smooth hypersurface, $u=0$ on $S$ | `connected`, `level` and `regular_level` prove connectedness, equality with the entire zero set in $\Omega$, and surjectivity of the Fréchet derivative of $u$ at each point of $S$. The set is explicitly the horizontal open segment. |
| Nonempty relatively open proper $\Sigma$, $v=0$ there, failure on $S$ | `relatively_open` uses the subspace topology on $S$. `nonempty`, `proper`, `vanishes` and `fails` give the patch, the zero trace and a witness at $(1/2,0)$, all in [`example_of_scale`](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L247-L275). |

The [paper](../note.pdf) also gives a product construction in dimensions $n>2$. The Lean declarations concern dimension two. No additional mathematical assumptions enter either theorem.
