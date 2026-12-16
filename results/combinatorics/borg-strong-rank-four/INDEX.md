# Strong rank-four Borg proof package

Read [00-manuscript.md](00-manuscript.md) first. This is the frozen package for the strong rank-four proof. The independent global referee checked the comparisons in A–F and replayed all four exact checks in G. No public version was submitted from this work session. The weak rank-four theorem is used as a dependency, not rederived.

| Part | File | Mathematical rôle |
| --- | --- | --- |
| Main | [00-manuscript.md](00-manuscript.md) | Statement, two-link reduction, shared pair comparisons, analytic rank and cover lemmas, complete case table. |
| A | [A-singleton-blocker.md](A-singleton-blocker.md) | A supported singleton in an exclusive transversal basis. |
| B | [B-one-empty-pair-basis.md](B-one-empty-pair-basis.md) | Exactly one supported pair basis empty, including one, two and three matching generators. |
| C | [C-both-empty-pair-bases.md](C-both-empty-pair-bases.md) | Both supported pair bases empty; ordinary cover numbers three and the unsupported ordinary two-cover case. |
| D | [D-common-pair-and-symmetric-bases.md](D-common-pair-and-symmetric-bases.md) | Common pair, two noncentred pair graphs, and two nontrivial stars. |
| E | [E-staggered-two-nontrivial-bases.md](E-staggered-two-nontrivial-bases.md) | Two nontrivial staggered pair graphs, all original-cover support choices. |
| F | [F-a-singleton-pair-basis.md](F-a-singleton-pair-basis.md) | Common ordinary pair supported on just one side and the terminal singleton pair basis, all leaf counts. |
| G | [G-exact-verifiers.md](G-exact-verifiers.md) | Four standalone exact JavaScript verifier blocks. |

To reproduce the checks, save each fenced JavaScript block in Appendix G to a separate file and run with Node.js. No external package is required. All four current blocks passed in a replay of about 38 seconds. G.1 certifies 82,010 labeled six-edge leafless incidence encodings (plus the smaller ones); G.2 tests 33,068 graphs identified on a shared ground, with 42,471 residual subsets needing direct rank replay; G.3 checks 167 four-label trace downsets with mixture weights 6/12, 7/12, 7/12, 8/12; G.4 has zero surviving integer states.

The local weight calculation in D.2 must use inclusion-maximal relative core faces, as in the current text and replay. The earlier trial that used every face of the downset is superseded. The native rank-five pair comparison and graph-cover theorem are proved analytically in the main text; the earlier diagnostic checks of these are no longer dependencies.

Scope: strong Conjecture 2.4 at rank four under the exact minimum-facet hypothesis, using the published weak rank-four theorem. Not a Lean formalization, not a higher-rank result, and not a proof of the separate unrestricted hereditary full-star conjecture. The weak theorem is pinned at MathNotSlop commit `f25119d9d1fb3c312b2344ef2d2b865f3cce51bb`, Theorem 1. The strong proof package was frozen on 16 December 2026 at 01:07 UTC after independent global review.
