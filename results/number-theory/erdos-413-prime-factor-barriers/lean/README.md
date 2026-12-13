# Lean proof of the prime-factor barrier bounds

The two headline statements are:

- [BarrierHeadline.lean](BarrierHeadline.lean), `OSP.Erdos413.published_proportion_rate`: the logarithm of the actual proportion in the small-prime relaxation on integers `m < n ≤ x`, divided by `(log log x)^2`, tends to `−ε/4` for every `ε > 0`.
- [BarrierPublished.lean](BarrierPublished.lean), `OSP.Erdos413.omega_and_Omega_barrier_upper_rate`: for both distinct and multiplicity prime-factor counts the proportion of actual barriers in `1 ≤ n ≤ x` is eventually at most `exp (−(ε/4−δ)(log log x)^2)`, for every `δ > 0`.

The only external theorem supplied as an argument is `PrimeHarmonicMertens` in [BarrierMertensWindow.lean](BarrierMertensWindow.lean): there is a real constant to which the prime harmonic sum minus `log log x` converges. This is the classical prime harmonic theorem of [Mertens](https://doi.org/10.1007/BF01410105). The proof checks the two finite CRT transfers, the model and truncation estimates, the logarithmic limit, and the final conversion to the exact counting intervals. It does not settle the infinitude question in Erdős #413.

## Replay

Use Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` built or cached. Let `source` be the absolute path to this directory. From the pinned Mathlib checkout:

```sh
export LEAN_PATH="$source"
while IFS= read -r m; do
  lake env lean -j1 --root="$source" -o "$source/$m.olean" "$source/$m.lean" || exit
done < "$source/build-order.txt"
```

The final axiom audits list only `propext`, `Classical.choice`, and `Quot.sound`. The external Mertens statement is a named theorem input, not a global axiom.
