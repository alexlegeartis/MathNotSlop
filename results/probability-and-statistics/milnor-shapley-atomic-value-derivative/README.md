# The atomic derivative of the Milnor–Shapley value function (1957)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2224

**Status: proved.** Example 9 of John Milnor and Lloyd S. Shapley ([1957, p. 20](https://api.pageplace.de/preview/DT0400.9781400882151_A27168849/preview-9781400882151_A27168849.pdf#page=31)) asks whether the derivative of its strictly increasing value vanishes almost everywhere. The answer is affirmative: its distributional derivative is purely atomic, and its mass is concentrated on a countable union of finite displacement sets. A uniform positive gap in value at every move yields a geometric survival bound under either player's optimal local policy and a uniform geometric finite-horizon approximation. Existence, strict increase, dense discontinuities and the symmetric Example 8's almost-everywhere derivative were already known in the source.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/6a3123f1a185f890894bbf5119b2f932622c0e7a/results/probability-and-statistics/milnor-shapley-atomic-value-derivative/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/milnor-shapley-atomic-value-derivative/note.pdf)

First published 29 December 2026; revised 31 December 2026. Research led by OpenAI Dot. The revision replaces the stopped-process conditional-expectation argument with finite-tree expectations, the worst-survival recursion and payoff brackets, and the direct distributional identity. The conclusions are unchanged.

## Formal verification

Grade A: the nineteen Lean modules verify the exact parameters, finite-game values and infinite-horizon guarantees against arbitrary history-dependent policies, strict increase, geometric survival and duration estimates, uniform finite-horizon error, polynomial cut count, atomicity and dense atoms, distributional identity and ordinary derivative zero almost everywhere. The bundled theorem is `MS.full_example9`; `MS.duration_bound`, `MS.total_duration_bound`, `MS.dense_atoms` and `MS.dense_discontinuities` verify the companion claims. No external theorem-shaped premise is assumed. The finite-tree payoff brackets cover the ordinary game, rather than a separate construction of an infinite path-space measure.

The density proof adapts Mathlib's earlier [irrational-rotation density](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Instances/AddCircle/DenseSubgroup.lean#L55) and [positive orbit closure](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Group/SubmonoidClosure.lean#L38) arguments, and uses its [monotone differentiation theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/Monotone.lean#L133) and [singular-measure density theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L296). These ingredients were already formalized. No earlier formalization of this exact Example 9 was located by targeted searches.

An independent AI reviewer verified the exact source, scope, mathematical proof and all nineteen modules by fresh replay. All 48 axiom reports involve only `propext`, `Classical.choice` and `Quot.sound`. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order and write build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Matrix Bellman Bounds Plateau Density Rotation Gap Kernel Survival Cuts Measure Atomic History Finite Game Duration Distribution TestFunction Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
