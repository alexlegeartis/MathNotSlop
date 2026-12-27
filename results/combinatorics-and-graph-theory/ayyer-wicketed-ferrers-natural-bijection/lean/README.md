# Ayyer’s wicketed Ferrers bijection in Lean

[The two public theorems](https://github.com/alexlegeartis/MathNotSlop/blob/a3251fe2b3b81141a2c5365cd6acf6b7a730964b/results/combinatorics-and-graph-theory/ayyer-wicketed-ferrers-natural-bijection/lean/Wicket.lean#L45-L59) implement the [note](../proof.md) for [Ayyer’s 2007 question, §5](https://cs.uwaterloo.ca/journals/JIS/VOL10/Ayyer2/ferrers-jis.pdf#page=9). Equation (20) specifies the product of four Ferrers factors and a Catalan factor. Footnote 2 permits Dyck paths.

`Wicket.ayyer_bijection` proves that the executable functions `forward` and `inverse` undo one another on their full domains and that `d.half = weight (forward d)`. The corollary `Wicket.fixed_half n` gives inverse maps between the two subtypes of weight `n` for every natural number `n`.

## Reproduce

From this directory, use the pinned Lean 4.29.0 toolchain. The project imports only the Lean standard library and its own modules. It needs no Mathlib checkout or cache.

```sh
lean --version
lake build
lake env lean Wicket.lean
lake env lean Examples.lean
```

The tested compiler is Lean 4.29.0 for Linux x86-64, commit `98dc76e3c0a9b856c9b98726b713fb04fab16740`. The entry point prints

```text
'Wicket.ayyer_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wicket.fixed_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no additional mathematical premises. For a further replay of all imported and local declarations in a fresh Lean kernel environment, run

```sh
lake env leanchecker --fresh -v Wicket
```

[Examples.lean](Examples.lean) checks both functions by definitional equality at half-perimeters 8, 12 and 18, including a positive minimum with both optional blocks. It also rules out a corner contact. The two diagnostic evaluations of the paper’s example print

```text
(18, [1, 2, 2, 4, 4], [true, false])
([1, 2, 4, 4, 5, 5, 5, 5], [2, 2, 2], 1, 4)
```

## Statement and proof guide

The source is a pair of nonempty row lists in positive, weakly increasing order, with integral offsets `A,B`. The field `room` compares the translated right end of inner row `j` with outer row `B+j-1`, using zero-based indices. This enforces the strict preceding-row test in Ayyer’s §§3.1–3.2. The target is `Ferrers × Ferrers × Ferrers × Ferrers × Dyck`. In boundary words `true` means east and `false` means north. For walks they denote up and down. A Dyck word is a nonnegative walk from zero to zero, including the empty walk. The weight counts its full length.

| Step in the note | Lean declarations in namespace `Wicket` |
| --- | --- |
| Rows and half-perimeter | [Rows](Wicket/Rows.lean) defines `Ferrers`, `Wicketed` and proves `diagram_word`, `word_diagram`, `half_diagram`. |
| Strict clearance | [Diagonal](Wicket/Diagonal.lean) proves `diagonal` and `gap_room`, converting exactly between row and gap tests. |
| Cut, separate end pairs, peel runs | [Frame](Wicket/Frame.lean) proves `Frame.chop_spec`, `Frame.gap_iff`, `Frame.top_iff`. [Edges](Wicket/Edges.lean) proves `edge_unpack`, `unpack_edge`. [Align](Wicket/Align.lean) recovers both offsets and proves `Middle.weight`. |
| Matching on both alphabets | [Walk](Wicket/Walk.lean) proves `split_join`, `join_split` and `runs_split`. The two unmatched counts give the endpoint heights above the common minimum. |
| Doubled steps and first return | [Catalan](Wicket/Catalan.lean) proves `runs_pairs`, `decoration_unmark`, `unmark_decoration`, `fork_fuse`, `fuse_fork` and `fuse_length`. |
| Two remaining binary words | [Packets](Wicket/Packets.lean) gives both parsing laws and lengths for `Alternating` and `Marked`. [Layout](Wicket/Layout.lean) proves `decode_encode`, `encode_decode` and `middle_weight`. |
| Enclose the four words | [Wicket.lean](Wicket.lean) assembles the two functions and proves the stated results. |

The theorem addresses the combinatorial question. The author's assessment of naturalness and the current status of the historical prize are outside its scope.
