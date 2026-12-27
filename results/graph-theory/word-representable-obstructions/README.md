# Odd boundaries and minimal obstructions to word-representability

**Area:** Graph theory.

**Question:** [Kitaev (2017), §9](https://arxiv.org/pdf/1705.05924). Characterize word-representable graphs by forbidden subgraphs.

**Result:** Recognizing minimal forbidden induced subgraphs is DP-complete even on four-colorable graphs of maximum degree at most five. Recognizing word-representable graphs on the same class is NP-complete. Theorem 5 proves these distinct statements by a reduction preserving minimal unsatisfiability.

Adding and halving boundaries of triangles, holes and diamonds generates a family of forbidden induced subgraphs. A finite simple graph is word-representable if and only if it contains none of them. Two strips of triangular prisms of lengths $s,t\ge5$ attached to one $K_4$ as in Theorem 2 give a family of minimal obstructions whose nonclique four-cycle equations alone admit a simultaneous solution with signs in $\{-1,1\}$.

For arbitrary assemblies of these blocks and strips, Theorem 3 characterizes word-representability and minimality. Theorem 4 gives a degree distinction on the assemblies: polynomial time at maximum degree five and NP-completeness at maximum degree six.

**Status:** Unconditional proofs of the criterion, the classification for the assemblies and the complexity results. Not formalized in Lean.

**Scope:** The criterion applies to every finite simple graph. The generated forbidden family is redundant and does not give a structural list of all minimal obstructions. The degree distinction is specific to the assemblies, not to all graphs.

**Background:** The proof starts from [Halldórsson, Kitaev and Pyatkin’s characterization by semi-transitive orientations](https://doi.org/10.1016/j.dam.2015.07.033). The boundary rules act on integral circulations; their finite completeness is proved in the note.

**Verification:** The proofs are independent of computation. Run `python3 check_colors.py` to check all 24 full and 36 incomplete color states, the six balanced face patterns, ordinary color interpolation, the nine nonclique four-cycles in the clause graph and all eleven vertex deletions.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Color check](check_colors.py)

The accompanying Python verifier reproduces the finite color checks used in the proof.
