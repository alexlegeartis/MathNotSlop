# Lean verification of Bar-Natan's two coupled equations

[Paper](../note.pdf) · [Proof](../proof.md) · [Original equations, p. 2](https://drorbn.net/AcademicPensieve/Projects/w-Computations/nb/FiftyDollarsBounty.pdf#page=2) · [Main theorem at the checked revision](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan.lean#L9)

## What is checked

The namespace is `BarNatan`. The main theorem has **no hypotheses**.

```lean
theorem elementary : Solution a₀ b₀ ∧ Initial a₀ b₀ ∧ ¬ Exchange a₀ b₀ ∧
    Dense {z | Regular a₀ b₀ z ∧ b₀ z ≠ 1/2 + a₀ z.swap}
```

[`first` and `second`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Equations.lean#L18-L27) are the two actual quotients. In the second right-hand numerator the exponential multiplies only `x*b'`. A prime means evaluation at `(y,x)`. [`Printed`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Equations.lean#L29-L34) guards each equation by its own nonzero denominators. Thus Lean's total division supplies no artificial values in the problem.

[`Solution`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Equations.lean#L36-L45) asks for real analyticity on the entire plane, a point with $xysuv\ne0$, and `Printed`. The point excludes a vacuous domain. For analytic pairs, $u\not\equiv0$ already implies density of such points by [`dense_regular`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Regular.lean#L49). `Initial` gives $(-1/4,1/4)$ at the origin and `Exchange` means $b(x,y)=1/2+a(y,x)$. Neither is assumed in `Solution`.

## From the paper to the declarations

| Paper | Lean proof |
| --- | --- |
| (1), (2) to (5) and back | [`balance`, `first_iff`, `left_cancellation`, `right_cancellation`, `second_iff`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Equations.lean#L98-L162) and [`solution_iff`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Regular.lean#L102). The reverse implication includes $x=0$ in (2). |
| Removable quotients | [`analytic_divY`, `analytic_divS`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Division.lean#L134-L178) prove joint analyticity, including the values on the lines. |
| Theorem 1, formula (6) | [`family_solution`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Family.lean#L76), [`parameter_family`, `family_parameter`, `classification`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Family.lean#L117-L156). The inverse recovers $k=(u+L(t))/s$ with the removable value. |
| Elementary pair (3) | [`a₀`, `b₀`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Elementary.lean#L9-L18) use only arithmetic, `exp`, `log` and cases at removable zeros. [`a₀_eq` and `b₀_eq`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Elementary.lean#L71-L77) identify them globally with the zero parameter. |
| Counterexamples | [`diagonal_gap`, `dense_failure`, `same_constants`, `distinct`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Examples.lean#L75-L110) and [`nonunique_fixed`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan.lean#L15). Density moves the strict gap from a singular diagonal point into the ordinary domain. |
| Theorem 2, equation (7) | [`unique_scalar`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Scalar.lean#L86), [`analytic_selected`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Selected.lean#L53), [`Solution.exchange_iff` and `unique_exchange`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Exchange.lean#L20-L93), [`Solution.exchange_iff_parity`](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Parity.lean#L70). |

The formalization covers the real plane. The exchange-selected solution is implicit. The proofs do not assert an elementary formula for it, verify each coefficient of the degree-ten series, classify complex germs, or treat the later full V system. No claim of priority or prize eligibility follows.

## Reproduce

Use [Lean 4.29.0](lean-toolchain) and the committed [Lake manifest](lake-manifest.json), which pins mathlib `v4.29.0` at `8a178386ffc0f5fef0b77738bb5449d50efeea95`. From the repository root with Lean installed via elan, run

```sh
cd results/analysis/bar-natan-fifty-dollar-functional-equations/lean
lean --version
lake --version
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get $(awk '/^import Mathlib/ {print $2}' BarNatan/*.lean | sort -u)
lake build
lake env lean BarNatan.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v BarNatan
```

The cache step downloads only dependencies of the imported mathlib modules. It uses the [mathlib cache endpoint](https://leanprover-community.github.io/blog/posts/modernizing-the-mathlib-cache-infrastructure/). The build elaborates the local proofs. The next command prints the axioms of thirteen declarations, and `leanchecker` replays all eleven local modules.

The check used Linux x86-64, Lean commit `98dc76e3c0a9b856c9b98726b713fb04fab16740` and Lake `5.0.0-src+98dc76e`. The build and kernel replay exited successfully. All thirteen checks returned the same three standard Lean axioms, with no additional axioms or admitted proofs. The main output was

```text
'BarNatan.elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarNatan.solution_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarNatan.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarNatan.nonunique_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarNatan.unique_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarNatan.Solution.exchange_iff_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
```
