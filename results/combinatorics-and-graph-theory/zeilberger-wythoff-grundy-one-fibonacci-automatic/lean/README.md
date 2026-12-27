# Wythoff's game, value one (SLOP Note 1845)

[Zeilberger's 30 April 2012 challenge 1](https://sites.math.rutgers.edu/~zeilberg/math640_12.html)
asks for a fast characterization of the positions whose Grundy value is one.
[Wythoff.lean](Wythoff.lean) proves the equivalence for every pair of natural
numbers. There are no external mathematical hypotheses.

## Replay

In this directory, with the [pinned Lean 4.33.1](lean-toolchain) toolchain, run

```sh
lake build
lake env lean Wythoff.lean
lake env leanchecker -v Wythoff
```

The package uses Lean's standard library. The first command checks all
dependencies, including the finite witnesses by kernel reduction. The
second rechecks the public statements and prints their axioms. The last
replays the package declarations with Lean's kernel. The main output is

```text
'Wythoff.zeilberger' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wythoff.grundy_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wythoff.mex_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wythoff.recognize_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All files are local. A clean replay needs neither Node.js nor Python.
There are no imported proof oracles or native-decision axioms.

## What to run

After building, use `lake env lean Examples.lean`. The examples call

* `pairAt n` to compute the indexed pair from the 164-state table,
* `test x y` to try the seven possible indices,
* `recognize x y` to run the two-track automaton on the two piles.

The separate function `G` in [Game.lean](Wythoff/Game.lean) recursively
takes mex over all actual options. It is useful for small examples.

## Crosswalk to the [note](../note.pdf)

All declarations are in namespace `Wythoff`.

| Result | Declarations and files |
| --- | --- |
| Theorem 1 with signed corrections, both orientations | [`zeilberger`, `grundy_one`, `formula_at`, `ordered`](Wythoff.lean) |
| Greedy digits, validity, table, enumeration and size bound | [`digits_spec`, `read_correct`, `pairAt_eq`, `digit_bound`](Wythoff/Algorithm.lean), [`row_ok`, `Path.unique`, `S_step`, `child`](Wythoff/Digits.lean) |
| Golden-ratio floor | [`golden`](Wythoff/Golden.lean) proves the two exact integer inequalities in §3. [`cannot_cross`](Wythoff.lean) proves uniqueness. |
| Eleven-index certificate | [`covered`](Wythoff/Blocks.lean) proves that all windows occur in the closed list. [`verified`](Wythoff/Certificate.lean) checks the [finite tests](Wythoff/Tests.lean). |
| From local tests to all indices | [`bounds`](Wythoff/Numbers.lean), [`coordinate`, `diagonal`, `increasing`, `crossing`](Wythoff/Consequences.lean) |
| Actual mex and the induction | [`mem_options`, `mex_spec`, `G_spec`](Wythoff/Game.lean), [`certificate`, `mex_certificate`, `layers`](Wythoff/Mex.lean) |
| Two-track certificate | [`plans_ok`, `zones_ok`, `flips`](Wythoff/PairChecks.lean), [`Run.functional`](Wythoff/Tracks.lean), [`accept_pair`, `accept_iff`](Wythoff/Plans.lean) |
| Executable membership tests | [`scan_correct`](Wythoff/Reader.lean) on arbitrary valid, optionally padded inputs. [`test_correct`, `recognize_correct`](Wythoff.lean) on natural numbers. |

The floor predicate is $E(n,p)\le0<E(n,p+1)$ for $E(n,p)=p^2-n(n+p)$.
For nonnegative arguments these inequalities express precisely the floor
of $n(1+\sqrt5)/2$. The proof uses the integer definition throughout.
The arithmetic-operation estimate in the note follows from the proved
digit-length bound and the fixed work per digit. No machine-level cost
model or optimal automaton size is asserted.

## Auditing the data

The [appendix](../note.pdf#page=6) and [original verifier](../check.js)
give the human-readable table. [Table.lean](Wythoff/Table.lean) packs the
two successors, the trailing-zero parity bit and the two signed offsets.
State 164 is used only for leading zeros, including the empty input.
Words are stored least significant digit first. Evaluation recurses on
the tail first, so both machines read from the most significant end.
[Data.lean](Wythoff/Data.lean) supplies 989 blocks and extension pointers.
[PairData.lean](Wythoff/PairData.lean) supplies the 825-state partial
recognizer, its symmetry map, 214 witness lists and 567 lists used in
the uniqueness check. State 825 is the implicit rejecting sink.

To regenerate the data with Python 3 and Node.js, run

```sh
python3 generate.py
git diff --exit-code -- Wythoff/Table.lean Wythoff/Data.lean Wythoff/PairData.lean
lake build
```

The generator compares the appendix with the JavaScript table, extracts
the pair machine and proposes the auxiliary data. Its search heuristics
need no proof. Lean proves the required closure and terminal properties
of the supplied integers directly. In particular the 40,497-state search
in `node ../check.js` and its minimization and pruning code are separate
from the formal proof. The proof also establishes the zero family from
the legal moves. No prior theorem about Wythoff's game is assumed.
