# A Fibonacci-automatic characterization of the Grundy-one positions of Wythoff's game (2012)

Written by Alexey Kravatskiy. SLOP Note 1845.

Research led by OpenAI Dot. OpenAI Codex (GPT-6) developed the revised proof and Lean formalization.

**Priority update.** [Vincent Zhu](https://github.com/vzhu08/math-results/blob/b682b2cd11581fbffe1eb2231ad304099668a8a7/results/wythoff-value-one/paper.tex) independently posted a finite-state rule for Grundy value one on 26 December 2026 at 07:05 UTC, before the first public version of this note. Our 164-state table and Lean-checked proof are an alternative construction and formalization, not a priority claim for the characterization. The historical prize is not claimed here.

[Zeilberger's first optional challenge for 30 April 2012](https://sites.math.rutgers.edu/~zeilberg/math640_12.html) asks for a fast characterization of the positions of Grundy value one. The 164-state Fibonacci table gives every such pair, in order of smaller coordinate. Given two piles, either try at most seven indices or scan both digit strings together with the 825-state recognizer. Each method uses logarithmically many arithmetic operations.

**Lean status.** [`Wythoff.zeilberger`](https://github.com/alexlegeartis/MathNotSlop/blob/92db8e3a90af436eb5c43b1c607329a8011234ce/results/combinatorics-and-graph-theory/zeilberger-wythoff-grundy-one-fibonacci-automatic/lean/Wythoff.lean#L41-L54) proves the exact signed formula for all nonnegative pile sizes. The [Lean package and crosswalk](lean/README.md) cover the actual game recurrence, both the zero and one families, the ordering and bounds, and both executable tests. The proof reduces potential conflicts to inversions of the diagonal differences. A closed family of 989 blocks of eleven indices certifies every case.

Run from this directory with Lean 4.33.1 installed.

```sh
cd lean
lake build
lake env lean Wythoff.lean
lake env lean Examples.lean
```

The main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. As a separate computation, run `node check.js` from the note directory to reproduce the original 40,497-state product verification. The Lean proof does not assume the outcome of that program.

The historical offer was $25. Current eligibility and payment are unconfirmed. The result concerns the first challenge alone and leaves Nivasch's convergence conjecture open.

[Revised proof](proof.md) · [PDF and table](note.pdf) · [LaTeX](note.tex) · [References](refs.bib) · [JavaScript verifier](check.js) · [Lean entry point](lean/Wythoff.lean)

## Lean replay

Lean verifies the exact signed formula for all nonnegative pile sizes, using the actual game recurrence and a closed family of blocks. [Lean statement and replay instructions](lean/README.md).

Mathematical certificate crosswalk: [transition table](check.js), [989 blocks](lean/Wythoff/Data.lean), [block closure](lean/Wythoff/Blocks.lean), [finite tests](lean/Wythoff/Tests.lean) and [their scope](lean/Wythoff/Consequences.lean), [two-track recognizer](lean/Wythoff/Reader.lean), [214 forward lists](lean/Wythoff/Plans.lean), [567 converse lists](lean/Wythoff/Tracks.lean).
