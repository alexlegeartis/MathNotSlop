# Aldous's Poisson lower bound at a fixed spanning-tree vertex (1990)

Research led by OpenAI Dot.

Let G be a finite connected simple d-regular graph and v any designated vertex. In a uniform spanning tree T, the cumulative distribution of deg_T(v)−1 is bounded above by that of Poisson(1), plus a uniform error at most 3/d. This proves Aldous's Conjecture 13, with a limit superior in place of its limit inferior. Complete graphs show the Poisson parameter one is asymptotically best possible.

- [Original 1990 formulation, Corollary 12 and Conjecture 13, author manuscript p. 15](https://www.cs.cmu.edu/afs/cs/user/glmiller/public/Scientific-Computing/F-11/RelatedWork/AldousRandomTrees.pdf#page=15).
- [Published article](https://doi.org/10.1137/0403039).
- [Burton–Pemantle 1993, transfer-current theorem and §5](https://arxiv.org/pdf/math/0404048).
- [Lyons–Peres, p. 125, mixed-binomial edge count with credit to Bapat 1992](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=142).
- [Nachmias–Peres 2022, uniform-root local limit](https://arxiv.org/abs/2011.08833).
- [Kúsz 2025, revised December 2026, weighted uniform-root local limit](https://arxiv.org/abs/2512.25001v2).

The proof compares the classical transfer-current determinant restricted to the specified vertex's star to a compression of the graph Laplacian. The independent mathematical reviewer proposed the improved linear spectral lower bound and trace estimate, reducing the original error of order 1/√d to order 1/d. The original proof remained valid, and the refinement was separately checked. No Lean or human certification is claimed. The result does not address the separate Conjectures 11 or 14, or a full Poisson limit at every fixed root without the additional mean hypothesis.