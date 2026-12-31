# The Tabor–Tabor convexity characterization in Banach spaces (2009)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2306

[Tabor and Tabor, Problem 1, p. 37 (2009)](https://www.impan.pl/shop/en/publication/transaction/download/product/90925#page=9) ([doi:10.4064/sm192-1-3](https://doi.org/10.4064/sm192-1-3)) asks whether both their uniform approximation and integral convexity characterizations extend to infinite-dimensional Banach spaces. A closed-cone reduction to the one-dimensional approximation theorem and a dense algebra of exponentials prove both extensions for arbitrary real normed spaces, even with globally defined strictly small rank-one affine tests. The source domain is compact and convex; no noncompact-domain claim is made.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/04067772d09c66a0db49790e8a6b8edd318d8a33/results/analysis/tabor-tabor-infinite-dimensional-convex-characterization/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis/tabor-tabor-infinite-dimensional-convex-characterization/note.pdf)

First published 29 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

## Formal verification

The nine Lean modules verify the two requested extensions and the finite-sum approximation with a single explicitly stated established external input, `Tabor.OneDimTheorem`: the dimension-one case of Tabor and Tabor's Theorem 1 (p. 31), on a nondegenerate real interval, with the source's nonstrict Lipschitz bound. The checked proof establishes all conditions when it uses this theorem. This input is an explicit theorem argument, not an added global axiom. The principal declarations are `Tabor.problem1_approximation`, `Tabor.problem1_rankOne_approximation` and `Tabor.problem1_integral`. The finite-sum approximation is separately checked in `Tabor.finite_sup_norm_approximation`. The standard scalar-projection measure-determination lemma `Tabor.scalar_projection_separates` has no such external input. The formalization does not assume Riesz representation or a new theorem about infinite-dimensional convexity.

An independent AI reviewer replayed all nine modules and checked the eleven axiom reports, each standard-only (`propext`, `Classical.choice`, `Quot.sound`), together with the proof and its correspondence to the source problem. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. A local replay in a separate output directory, ending with all axiom reports in Main:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Base Line Pullback Exps Cone Approx MeasureUnique Integral Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
