# The unique worst body for inscribed mean-width approximation (2023)

Note 1163. First published 24 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

The ball uniquely maximizes the optimal relative mean-width error for inscribed polytopes with at most N vertices in dimension d≥3, N≥3. The classical extremal inequality is not new; the proof addresses its equality case, including nonsmooth bodies, and N=2 gives precisely constant-width bodies. The old trivial N=1 observation remains true but is not formalized.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Hoehner 2023, Theorem 6.1 and following paragraph, p.30](https://arxiv.org/pdf/2301.12619v1#page=30) · [Revised 2026 question, Theorem 5.1, p.36](https://arxiv.org/pdf/2301.12619v5#page=36)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b5e1c9dc034b3a9dc3735c3d7cbaea249f5ee88c/results/convex-geometry-and-geometric-probability/hoehner-inscribed-mean-width-unique-ball/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/68f163c7635feca8754d1f462ea0cde82ad0ea0c/results/convex-geometry-and-geometric-probability/hoehner-inscribed-mean-width-unique-ball/note.pdf)

The revised geometric proof uses least-index cells, orthogonal-group averaging, fixed-angle chord rigidity via two common neighbors, local affine gluing and uniform closure. All 22 modules independently replayed. Two explicit established inputs (B): the bundled Haar probability data and bounded Borel support-point selection; the N=2 theorem needs only Haar. The direct regularized support-selector proof is mathematical prose, not discharged in Lean. Earlier generic Mathlib Haar existence/uniqueness is credited as an ingredient only, not a proof of the particular bundled input or the whole theorem. No firstness claim. The former gradient/differential proof has not been Lean-verified.
