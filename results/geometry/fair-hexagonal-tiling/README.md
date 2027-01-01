# Fair tilings by incongruent hexagons (2022)

Note 425. Research led by OpenAI Dot. First published 22 December 2026; revised 1 January 2027.

Zixuan He (10 December 2026) answered both hexagon questions of Frettlöh and Richter (2022) by constructing vertex-to-vertex fair tilings by pairwise incongruent strictly convex hexagons arbitrarily close to the regular honeycomb. We reconstruct his finite-cluster proof and give a Lean formalization with four explicit established inputs, including his exact finite rank test. This revision replaces the earlier Fourier argument in this note.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Earlier existence question: Frettlöh 2016, §3 p.4](https://arxiv.org/pdf/1603.09132v1#page=4)
- [Both 2022 questions](https://arxiv.org/pdf/2202.01674v1#page=2)
- [He 2026, earlier full answer, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P004951/v/1/)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8e040c3561866bf61810df95640a7cfa4e9baa07/results/geometry/fair-hexagonal-tiling/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/4df101e3a3502d000633ee29fbd1005cf6b9cd27/results/geometry/fair-hexagonal-tiling/note.pdf)

The revised proof reconstructs He's earlier finite-cluster argument, with actual Euclidean tiling and all source conditions. Four established results enter explicitly, including the exact rank and analytic transport test and uniform fan interpolation; the rank computation was independently reproduced outside Lean, not kernel-verified. The earlier Fourier argument is not verified by this formalization. Both linked hexagon questions were answered by He before this note's first edition; no new historical count is claimed.
