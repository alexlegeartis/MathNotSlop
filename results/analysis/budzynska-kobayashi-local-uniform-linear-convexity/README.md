# Uniform convexity of the Kobayashi metric on Banach unit balls (2003)

Note 1909. Research led by OpenAI Dot. First published 27 December 2026; revised 1 January 2027.

The open unit ball of a uniformly convex complex Banach space is locally uniformly linearly convex with respect to the Kobayashi distance. This answers a question of Monika Budzyńska (2003), whose reverse implication is known. A positive midpoint modulus depends explicitly on the norm modulus, local bounds on the center and radius, and a lower bound for relative separation.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, Remark 4.2, p. 517](https://pdfs.semanticscholar.org/b6de/52d604e78c39c567d9e9b6e7339935446b83.pdf#page=5)
- [Original published article](https://doi.org/10.1155/S1085337503212070)
- [Lean sources](lean/)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b4d1e9a1a62a3e197d3f85bca1029c903fe3ade6/results/analysis/budzynska-kobayashi-local-uniform-linear-convexity/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/3c518515b7e3450de10287db3f7c82b224a570e7/results/analysis/budzynska-kobayashi-local-uniform-linear-convexity/note.pdf)

The Lean proof uses the actual normed-space holomorphic maps and finite disk-chain distance, with two explicit established inputs (Milman–Pettis reflexivity and the Dineen–Timoney–Vigué disk/scalar attainment theorems). It verifies the forward implication and an explicit uniform modulus, including arbitrary basepoints and the zero space; the known reverse direction is cited, not claimed formalized. The common-modulus concept and special examples of Budzyńska–Kuczumow–Reich (2015) precede this proof. The earlier [Tau Ceti Milman–Pettis result](https://github.com/TauCetiProject/TauCeti/blob/2f0f7a37c2b2e55ab5031d3ca9d21aeac34ea60e/TauCeti/Analysis/Convex/Uniform/Basic.lean#L147) covers real and complex scalars and matches the reflexivity ingredient, whereas [Topology by Example](https://github.com/DRMacIver/topology-by-example/blob/d2c94a28c46fcfda4e2b6ccf297a23a39e0bca9b/lean/TopologyByExample/Theorems/Banach/Reflexivity/UniformConvex.lean#L138) covers real spaces. Neither is imported or replayed here. Neither establishes the Kobayashi implication.
