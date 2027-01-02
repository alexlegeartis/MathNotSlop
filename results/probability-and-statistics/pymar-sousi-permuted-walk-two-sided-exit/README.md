# An odd-radius family of slow permuted random walks (2013)

Note 1627. Alexey Kravatskiy. Research led by OpenAI Dot. First published 26 December 2026; revised 2 January 2027.

We give a single fixed-permutation formula attaining two-endpoint mean exit time $n(n+1)$, instead of the identity value $n^2$, at every odd positive radius $n$. The original identity-maximization question, communicated by Yuval Peres and recorded by Pymar and Sousi (2013), was refuted earlier by Zixuan He on 10 December 2026. The uniform odd-radius family is a companion to this prior solution, not a new resolution of the original question. We prove the exact means by a bounded-potential argument and make no firstness or maximization claim.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib)
- [Original question, Section 4](https://arxiv.org/pdf/1304.6704v1#page=9) · [Earlier He result](https://worldresearchstate.com/research/papers/WRS-P006078/v/1/) · [Lean](lean/) · [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/aac4bc13681f65f8213fd95eaace7b0bef178f3e/results/probability-and-statistics/pymar-sousi-permuted-walk-two-sided-exit/lean) · [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/pymar-sousi-permuted-walk-two-sided-exit/note.pdf)

The Lean formalization verified the full fixed permutation and actual first hit after mapping the proposal; fair independent bit law, identity mean, explicit odd-radius means, and genuine finite hitting-time expectations. It verifies He’s earlier seven-state witness for comparison, not as a new discovery. All nine accepted modules independently replayed and 86 named declarations use only standard Lean axioms or none (grade A). No external theorem parameters, firstness, exact maximization, or general even-radius claim.

## AI Usage

OpenAI Dot developed the odd-radius construction, revised its proof using the bounded-potential argument, checked earlier literature and formalized the stated results. The finite witnesses at radii one and three are earlier results of Zixuan He.

## AI Reviewers

A separate OpenAI Dot review reconstructed the revised proof, checked the original question and earlier paper, tested the seven-state witness by exact arithmetic and independently replayed all nine accepted modules. This is AI review.
