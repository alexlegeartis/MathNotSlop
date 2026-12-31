# The intrinsic-volume Loomis–Whitney conjecture (2011)

Note 1445. Alexey Kravatskiy.

Research led by OpenAI Dot. First published 25 December 2026; revised 31 December 2026.

For every nonempty compact convex set \(K\subset\mathbb R^n\) and \(1\le m<n\), its \(m\)th intrinsic volume is at most \(1/(n-m)\) times the sum of the \(m\)th intrinsic volumes of its coordinate hyperplane projections. The proof uses classical linear shadow-system convexity and Euler's identity; it extends to weighted tight frames. The note also gives all coordinate equality cases, the stronger sharp answer to Campi–Gardner–Gronchi's Problem 7.1, and an iterated coordinate subspace bound.

Primary sources: [Campi–Gronchi 2011, Eq. (27)](https://www3.diism.unisi.it/~campi/LWestimates3.PDF#page=13), [Campi–Gardner–Gronchi 2013 preprint Problem 7.1](https://arxiv.org/pdf/1311.7076v2#page=24).

**Correction, 31 December 2026.** The previous version wrongly asserted that every compact convex set has a coordinate box with matching projection data. The revision gives an explicit lower-dimensional counterexample and withdraws that claim and its dependent consequence. The main inequality, equilibrium condition, equality characterization and both corollaries do not depend on a matching box and remain unchanged. No accepted Lean verification of the revised note is claimed.

[Proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [References](refs.bib) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/campi-gronchi-intrinsic-volume-loomis-whitney/note.pdf)
