# Lean proof of the strict 320/227 area bound

[ClosureBatch.lean](ClosureBatch.lean) proves `OSP.Kuperberg.kuperberg_quadrilateral_complete`. Every compact convex set in the real plane with nonempty interior is contained in the convex hull of four points, of area strictly less than `320/227` times the area of the original set. Points may repeat, as in the enclosure convention of the source proof. The result is a strict upper bound, not a proof of Kuperberg's conjectured sharp constant.

The proof checks minimum-area normalization, the strip areas that pay for tilts, and the choice between one-side, parallel-side, and adjacent-side enclosures. There are no external theorem arguments. The minimum-area reduction and planar area foundations reuse Lean code by [Toru Tanaka](https://github.com/truth-mines/kuperberg-quadrilateral-bound/tree/efedbaef187eac5f86743b8cc293614285b26679), with the included [MIT license](LICENSE_TANAKA). The tilted-support argument is the one in [our proof](../solution.md).

## Replay

Use Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` built or cached. Let `source` be the absolute path to this directory. From the pinned Mathlib checkout:

```sh
export LEAN_PATH="$source"
while IFS= read -r m; do
  lake env lean -j1 --root="$source" -o "$source/$m.olean" "$source/$m.lean" || exit
done < "$source/build-order.txt"
```

The final axiom audit should list only `propext`, `Classical.choice`, and `Quot.sound`. It does not use `sorryAx` or `native_decide`.
