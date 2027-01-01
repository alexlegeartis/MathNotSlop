# Codimension of the heart of a convex body (2012)

Note 1346. Research led by OpenAI Dot. First published 24 December 2026; revised 1 January 2027.

We prove Brasco and Magnanini's 2012 conjecture about the dimension of the heart of a convex body. If $M$ is its centroid and $E$ is the span of its mirror symmetry normals, the heart has affine hull $M+E^\perp$ and contains a ball of positive relative radius about $M$. A symmetric folded cap controls transport under reflection. An elementary compact-group argument gives a linear lower bound for this transport in terms of the distance from the orthogonal symmetry group.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, Remark 2.5, p. 4 (2012)](https://arxiv.org/pdf/1202.5223v1#page=4); [2013 published chapter](https://doi.org/10.1007/978-88-470-2841-8_4)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/4585f04e45274c615f4d9f1e82e599bf5616828d/results/convex-geometry-and-geometric-probability/brasco-magnanini-heart-codimension/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/07c60c235092e4a22fef0f2d2a6c527d29087271/results/convex-geometry-and-geometric-probability/brasco-magnanini-heart-codimension/note.pdf)

The Lean proof checks the full conjecture and both quantitative Wasserstein estimates with no additional theorem assumptions. Earlier folding identities, the one-symmetry converse and generic formalized measure-theoretic ingredients are explicitly credited.
