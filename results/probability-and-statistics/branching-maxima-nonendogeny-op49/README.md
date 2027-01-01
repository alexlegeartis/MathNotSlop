# Nonendogeny of branching-random-walk maxima (2004)

Note 393. First published 22 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

Zixuan He (20 December 2026) answered Aldous and Bandyopadhyay's Open Problem 49 by a conditional tail comparison propagated through generation cuts. This revision credits and formalizes that argument, replacing He's independent thinning comparison with a deterministic product inequality. The conditional law given the whole innovation tree has positive tail at every finite threshold for every proper real invariant recursive tree process under the source speed hypotheses. The all-real tail comparison and interval-mass bound are elementary consequences of the same mechanism. No independent new resolution or historical count is claimed.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Original question, 2004 preprint p.38](https://arxiv.org/pdf/math/0401388v1#page=38) · [Lemma 47 and OP49, v3 p.39](https://arxiv.org/pdf/math/0401388v3#page=39)
- [Earlier full answer: He, WRS-P011146-v1](https://worldresearchstate.com/research/papers/WRS-P011146/v/1/) · [He's actual paper](https://worldresearchstate.com/research/papers/WRS-P011146/v/1/paper.pdf)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/52f33c43bf3cb2b562d9fa2022abf32a89d9d9c0/results/probability-and-statistics/branching-maxima-nonendogeny-op49/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/branching-maxima-nonendogeny-op49/note.pdf)

Twelve Lean modules independently replayed. Grade A for the general positive-increment conditional tail theorem; grade B for the source specialization (one explicit known finite-endpoint speed comparison of Lemma 47 under (24), (60), at the actual finite speed). Conditional expectations, countable product probabilities and Lévy upward convergence are actually used from Mathlib, not supplied as typed mathematical assumptions. No proof of original Lemma 47, centered-maxima convergence, or existence of a proper fixed point is claimed.
