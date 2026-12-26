# The density of separable integers in Lean 4

[The note](../note.pdf) proves the 1978 Erdős–Hall density conjecture. The
declaration [`ErdosHall.separable_isLittleO`](ErdosHall.lean#L91-L104)
proves $A(x)=o(x)$ for real cutoffs. The same file proves the natural density
limit and its integer little-o form.

## Reproduce

From this directory with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean ErdosHall.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose ErdosHall
```

The project pins Lean 4.29.0 and Mathlib
[`8a178386`](https://github.com/leanprover-community/mathlib4/tree/8a178386ffc0f5fef0b77738bb5449d50efeea95).
The last command replays the declarations in all nine project modules
against their imports. The three `#print axioms` commands report only
`propext`, `Classical.choice` and `Quot.sound`.

The [crosswalk](CROSSWALK.md) traces both density estimates to elementary
lemmas in this project. No normal-order or divisor-concentration theorem
is assumed.
