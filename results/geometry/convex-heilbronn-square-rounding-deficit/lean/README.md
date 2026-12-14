# Lean verification: the rounding deficit in the convex Heilbronn problem

The main declaration is `OSP.HeilbronnRounding.heilbronn_rounding_deficit` in
[Heilbronn.lean](Heilbronn.lean). For every integer n ≥ 16 not divisible
by four, it verifies both constants in
`1/(1225 n²) ≤ 1 − n³ Cₙ/32 ≤ 896/n²`.
Here `optimum` is the supremum of the achievable minimum triangle areas for
strictly convex polygons in the unit square, indexed counterclockwise.

## Published theorem inputs

Both inputs are explicit theorem arguments to the endpoint, not global axioms:

- [D. Trela, *The smallest vertex triangle in a fixed polygon*, Lemma 2.1](https://arxiv.org/html/2611.33233v1#S2).
  The minimum-area vertex triangle of a counterclockwise convex polygon
  with extreme vertices is attained by an ear. The exact interface is
  `TrelaEarMinimum` in [UpperCompleted.lean](UpperCompleted.lean).
- [Trela, Theorem 2.2 and its proof, specialized to the unit square and its direction diamond](https://arxiv.org/html/2611.33233v1#S2).
  The proof supplies the cyclically turning normalized edge directions and
  the Manhattan perimeter bound of four. The interface `TrelaDiamondDirections`
  records the directions by a lifted parameter with one unit per diamond
  side, total increment four, and consecutive increments less than two
  (turns less than a half-turn). It includes no stability or rounding conclusion.

Lean constructs and closes the grid polygon, verifies square containment,
strict convexity and the area estimate for every ear, then applies Lemma 2.1.
For the other direction it proves the determinant stability by AM–GM and
Cauchy–Schwarz, finds samples near two adjacent diamond corners, and verifies
the integrality gap using the arc between them. This version does not need to
move four directions or invoke Pinsker's inequality. The final axiom audit
lists only `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
Let `source` be the absolute path to this directory. From the pinned Mathlib checkout:

```sh
export LEAN_PATH="$source"
while IFS= read -r module; do
  lake env lean -j1 --root="$source" -o "$source/$module.olean" "$source/$module.lean" || exit
done < "$source/build-order.txt"
```
