# Pairwise union areas do not order total union areas of translated squares (Capoyleas–Pach, 1991)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1762

**Status:** Refutation (★★★). Three distinct axis-parallel unit squares suffice for a strict reversal between corresponding pairwise union areas and total union areas, and no strict reversal is possible with fewer squares. Pairwise union areas also fail to determine total union areas arbitrarily near coincident triples. This answers the distinct-pair interpretation of [Capoyleas and Pach, §4, p. 57 (1991)](https://cccg.ca/proceedings/1991/paper14.pdf#page=4). The literal diagonal strict premise is impossible for nonempty families. The result is not a counterexample to the distance-based Kneser–Poulsen theorem.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/04067772d09c66a0db49790e8a6b8edd318d8a33/results/geometry/capoyleas-pach-unit-square-pairwise-unions/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/capoyleas-pach-unit-square-pairwise-unions/note.pdf)

First published 26 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

## Formal verification

All mathematical conclusions are verified without additional mathematical premises. The nine Lean modules use actual planar Lebesgue measure, real-coordinate closed unit squares and genuine set unions. They prove the exact rational witness and its gap, impossibility of strict reversal for fewer than three squares, the literal diagonal obstruction, and both local claims with distinct squares for every positive coordinate-neighborhood size. Main declarations include `Squares.capoyleas_pach_distinct`, `Squares.minimal`, `Squares.diagonal_impossible`, `Squares.local_nonidentification_distinct` and `Squares.local_strict_reversal_distinct`.

An independent AI reviewer replayed all nine modules, checked all 34 axiom reports (each standard-only: `propext`, `Classical.choice`, `Quot.sound`) and verified the proof's exact correspondence to the source. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in this order, with the axiom audit in the final module:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Geometry Config Witness Algebra Continuity Local Dilation Distinct Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
