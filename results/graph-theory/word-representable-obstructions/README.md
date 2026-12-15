# Odd boundaries and minimal obstructions to word-representability

**Area:** Graph theory.

**Question:** [Kitaev (2017), §9](https://arxiv.org/pdf/1705.05924). Characterize word-representable graphs by forbidden subgraphs.

**Result:** Adding and halving boundaries of triangles, holes and diamonds generates a family of forbidden induced subgraphs. A finite simple graph is word-representable if and only if it contains none of them. Two strips of triangular prisms of lengths $s,t\ge5$ attached to one $K_4$ as in Theorem 2 give a family of minimal obstructions whose nonclique four-cycle equations alone admit a simultaneous solution with signs in $\{-1,1\}$.

**Status:** Unconditional proof of a criterion and an explicit family of minimal obstructions. Not formalized in Lean.

**Scope:** The criterion applies to every finite simple graph. The generated forbidden family is redundant and does not give a structural list of all minimal obstructions.

**Background:** The proof starts from [Halldórsson, Kitaev and Pyatkin’s characterization by semi-transitive orientations](https://doi.org/10.1016/j.dam.2015.07.033). The boundary rules act on integral circulations; their finite completeness is proved in the note.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
