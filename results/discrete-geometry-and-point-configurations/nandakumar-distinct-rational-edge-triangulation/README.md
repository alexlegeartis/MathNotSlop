# A nearly equilateral triangulation with distinct rational edge lengths (2020)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 24 December 2026; revised 31 December 2026.

For every real $R>1$ and $\eta>0$, there is a locally finite, edge-to-edge triangulation of the Euclidean plane with rational-coordinate vertices and mutually distinct rational edge lengths in $(1,R)$. It is a piecewise affine bi-Lipschitz image of an equilateral tessellation, with every point moved by less than $\eta$. No three distinct vertices are collinear. This answers the basic [MathOverflow question 351047 of R. Nandakumar (24 January 2020; clarified in 2022)](https://mathoverflow.net/questions/351047/triangulating-the-plane-using-edges-of-unique-rational-lengths), not the separate equal-area, equal-perimeter or integer-length variants.

[PDF](note.pdf) · [LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/84649311f816069b87606001c49839f656fb28bf/results/discrete-geometry-and-point-configurations/nandakumar-distinct-rational-edge-triangulation/lean)

**Verification.** Lean grade B: the sole explicit external mathematical input is the established rational three-anchor density theorem of [Corvaja–Turchet–Zannier, Theorem 1 (2025)](https://doi.org/10.1007/s10711-025-01019-0), [preprint Theorem 1.1](https://arxiv.org/pdf/2403.02030v2#page=2). The revised proof follows the checked quadratic lattice ordering and global barycentric displacement. Rational-coordinate recovery, finite avoidance, well-founded placement, exact geometric incidence, and global piecewise affine bi-Lipschitz homeomorphism are verified; all twelve modules independently replayed.

**Related work.** Berry's rational-distance theorem under a rational-side hypothesis, Geelen–Guo–McKinnon's finite cubic-graph perturbation, and finite rational-distance approximation results of Dubickas and Benediktovich are antecedents. [Kintali's preprint](https://hexagonmath.org/2612.03660v1) states an integral-drawing theorem for finite planar graphs; [Zhou's preprint](https://aixiv.online/abs/2612.13127v1) uses the same three-anchor density theorem for finite $3$-degenerate graphs. These do not assert the bounded distinct-length whole-plane triangulation here.

**AI Usage.** OpenAI Dot (Astra 6.2 Ultra) developed the construction and proof, located the arithmetic antecedents, and checked the original question and priority sources. OpenAI Dot subsequently formalized and refined the proof.

**AI Reviewers.** Separate AI reviewers checked the source question, mathematical proof, exact external premise and formal scope; independent Lean replay verified all twelve modules and axiom reports.
