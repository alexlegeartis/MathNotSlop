# Lean verification: covering a disk with disks of prescribed radii

[CountableCover.lean](CountableCover.lean) proves both statements at the exact threshold of **49/20** for the sum of squared radii (equivalently, total disk area at least (49/20)π):

- `finite_cover_at_49_20`: every finite family of nonnegative radii admits a covering by translations.
- `countable_cover_unit_disk`: a finite prefix already covers when the squared sum of the given nonnegative sequence is at least 49/20, including a divergent squared sum.

## Published inputs

The final declarations take the following geometric results as explicit arguments. They are not assumed as Lean axioms.

- [Dumitrescu–Jiang, *Covering a disk by disks*](https://emis.de/ft/11182), Lemma 1 (Januszewski rectangle bound), and Lemma 2 (coverage of a cap by two disks). Their interfaces appear in [RectBudgets.lean](RectBudgets.lean) and [CapMix.lean](CapMix.lean).
- [Fekete et al., *Worst-Case Optimal Covering of Rectangles by Disks*](https://doi.org/10.1007/s00454-023-00582-1), Theorem 3.1 (long rectangles and squares) and Lemmas 3.3–3.4 (bounded radii). Their interfaces appear in [RectBudgets.lean](RectBudgets.lean) and [AnnularCover.lean](AnnularCover.lean).

All subsequent steps are proved in Lean. In particular, the five cap stages and the annular branch imply geometric covering for each accepted interval box. An exact integer verifier covers the whole sorted four-radius region. Its replay visits 57,723 nodes with 28,862 leaves and checks a maximum paid budget of 689613632695189 grid-square units, strictly below (49/20)·2^48. That strict margin lets the proof use a finite prefix in the countable case even at equality.

## Replay

Use Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` built or cached. Let `source` be the absolute path to this directory. From the pinned Mathlib checkout:

```sh
export LEAN_PATH="$source"
while IFS= read -r m; do
  lake env lean --root="$source" -o "$source/$m.olean" "$source/$m.lean" || exit
done < "$source/build-order.txt"
```

The two final axiom audits list `propext`, `Quot.sound`, `Classical.choice`, and the compiler-trust axiom of `native_decide` for the one covering certificate used by the final proof. Neither theorem uses `sorryAx`.
