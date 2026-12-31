# Indecomposable Infinite-Fold Covers by Unit Balls (2007/2009)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2531

**Status: Refuted.** For every integer $n\ge4$, a countable family of distinct closed Euclidean unit balls covers every point of $\mathbb R^n$ infinitely often but has no two disjoint ordinary subcovers. This refutes the universal assertion in Problem 8.6(2) of Márton Elekes, Tamás Mátrai and Lajos Soukup, first in their [27 December 2007 draft, p. 24](https://www.renyi.hu/~emarci/fold.pdf#page=24), then in the [2009 arXiv preprint, pp. 36–37](https://arxiv.org/pdf/0911.2774v1#page=37) and [2011 journal version, p. 126](https://www.impan.pl/shop/publication/transaction/download/product/88508#page=32). The fixed-radius spherical realization of the rooted-tree incidence obstruction gives the result for translates of a single closed unit ball. Earlier finite-fold open-ball, rectangle, rotated-square and unbounded-set constructions are distinct and credited. No minimal-dimension claim or answer to the adjacent cube or planar convex-set questions is made.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/06f7da389e88ba736044ae1b64d98d5bce203f6b/results/geometry/elekes-matrai-soukup-infinite-fold-unit-ball-covers/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/elekes-matrai-soukup-infinite-fold-unit-ball-covers/note.pdf) · [Citation](CITATION.bib)

First published 30 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

## Formal verification

The eight Lean modules verify `EMS.indecomposable_infinite_unit_ball_cover` and `EMS.indecomposable_infinite_unit_ball_translate_cover` for every finite dimension $n\ge4$. They establish the actual Euclidean distances, binary intervals, compact envelope and countable extra endpoints, tree-centre injectivity, infinite witness incidences, obstruction to two colours, and completion by countably many safe dense and tangent centres. `EMS.unit_ball_injective` and `EMS.unit_ball_translate` ensure the actual family of balls is distinct, and `EMS.twoCover_iff_disjoint_subcovers` verifies equivalence between a partition into ordinary covers and two disjoint subcovers. No additional theorem assumptions are used.

The full result is graded A. An independent AI reviewer checked the source question, the complete geometric and combinatorial argument, and freshly replayed all eight modules. All 26 axiom reports involve only `propext`, `Classical.choice`, and `Quot.sound`.

The related positive no-singleton-intersection result studied by [Jared León (2026)](https://arxiv.org/abs/2612.39222v1) has an earlier [Lean formalization of Erdős problem 602](https://github.com/lefttosolve2/open-math-agents/blob/22861750a4856661bf68124dc18ff82b389774df/proofs/Erdos602.erdos_602.lean), credited by León to Cameron-Lyons, fyremael and PetrouilFan. Our witness incidences include singleton intersections, so this is not a formalization of the present unit-ball problem and is not an input. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order, writing build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Binary Cantor Coordinates Tree SafeOpen Tangent Global Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
