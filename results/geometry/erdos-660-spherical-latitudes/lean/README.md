# Lean verification: distances in spherical latitude polygons

The verification uses the exact squared distance of two points on the unit sphere. Squaring preserves the number of distinct distances. The main declarations are:

- [LatitudeAssembly.lean](LatitudeAssembly.lean), `erdos660_latitudes`: for arbitrary orders and phases, the number of nonpolar points is at most twice the number of distances plus r + 88 choose(r,2), where r is the number of distinct latitudes. Adding one or two poles cannot decrease the distance count.
- [ArithmeticLatitudes.lean](ArithmeticLatitudes.lean), `erdos660_arithmetic` and `number_of_arithmetic_keys`: for common odd order m coprime to 30, rational radii and heights, and phases whose complex exponentials are 2m-th roots of unity, the distance count is at least g (m−1)/2, where g is the number of distinct offset–amplitude pairs and g ≥ r.
- [KeyFormula.lean](KeyFormula.lean), `arithmetic_keys_formula`: g = r + 2 choose(a,2) − choose(u,2) + e a, with a the number of positive absolute heights, u counting those occurring with a single sign, and e indicating the equator.
- [EqualOrders.lean](EqualOrders.lean), `equal_order_subset_bound` and `equal_order_many_distances`: for equal orders and unrestricted phases, the finite bound for any k distinct offset–amplitude pairs and the divergence consequence (given W, the count is at least Wrm whenever r ≥ 64(W+1), m ≥ 1408Wr and m ≥ 8).

## Published theorem inputs

- [F. Beukers and C. J. Smyth, *Cyclotomic points on curves*, §4.1](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf): the degree-appropriate bound of 44 torsion points for the Newton diamond of area 2 unless there is a nonconstant torsion coset. The exact hypothesis used is `BeukersSmythDiamond` in [TorsionOverlap.lean](TorsionOverlap.lean).
- [H. B. Mann, *On linear relations between roots of unity*, Theorem 1](https://doi.org/10.1112/S0025579300005210): in a minimal relation on at most five roots of unity over the rationals, ratios have order dividing 30. The input `MannFive` in [SparseMann.lean](SparseMann.lean) states the resulting equality of thirtieth powers. Lean derives the sparse independence and remaining arithmetic arguments.

These are named theorem arguments, not global axioms. The final axiom audits list only `propext`, `Classical.choice`, and `Quot.sound`. The results concern the stated latitude configurations and do not solve the general Erdős #660 problem for convex polyhedra.

## Replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Let `source` be the absolute path to this directory. From the pinned Mathlib checkout:

```sh
export LEAN_PATH="$source"
while IFS= read -r m; do
  lake env lean -j1 --root="$source" -o "$source/$m.olean" "$source/$m.lean" || exit
done < "$source/build-order.txt"
```
