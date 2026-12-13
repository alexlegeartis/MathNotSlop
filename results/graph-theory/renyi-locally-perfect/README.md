# Exact Rényi Radii for Locally Perfect Confusability Graphs

**Proof date:** December 8, 2026.

For any finite graph whose open neighborhoods are perfect, the minimum Petz–Rényi information radius is the logarithm of the fractional packing number for orders from one half through two. Thus the minimum Holevo capacity and the regularized and single-letter no-signalling simulation costs all coincide. This applies to every triangle-free graph and every line graph.

[PDF](note.pdf) · [Proof](solution.md) · [LaTeX source](note.tex)

## Lean replay

Lean checks the complete local-perfectness argument, including the radius equalities, the operational squeeze and the triangle-free, line-graph and odd-cycle consequences. The replay takes rational LP attainment, Lovász's perfect-graph coloring results, Mghirbi and Douglas’s projection formula and endpoint identities, and the Duan–Winter chain as named published inputs.

[Scope and replay instructions](lean/README.md) · [Main theorem](lean/WeightedPerfect.lean) · [Verifier](lean/verify.py)
