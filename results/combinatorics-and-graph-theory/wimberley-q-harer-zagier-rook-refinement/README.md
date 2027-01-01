# A rook-placement refinement of Wimberley's q-Harer–Zagier identity (2013)

Note 1277. First published 24 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

We prove the product formula for weighted rook placements with exactly k occupied initial columns, allowing arbitrary rectangles. The recurrence reduces the width bound when its last column is absent from the shape, or removes the final row. For square boards its individual terms are Wimberley's conjectured summands. The 2014 preprint explicitly credits Stanton's 2013 private-communication proof of the earlier summed identity; we do not claim first proof of that sum, nor a direct bijection to the product factors. The exact unweighted occupied-initial-column count is already [Kerov, 1997 Russian original, p.142, Eq.(5.1)](https://www.mathnet.ru/eng/znsl471). Our normalized recurrence belongs to the general two-parameter normal-ordering enumeration of Mansour–Oussi–Schork, with the opposite parameter relation to the special Blumen evaluation.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Original 2013 report Conjecture 5.2, p. 16](https://math.mit.edu/documents/spur/2012Wimberley.pdf#page=16) · [2014 preprint including Stanton credit, Remark 5.5](https://arxiv.org/pdf/1412.3182v1#page=16)
- [Exact cancellation orientation](https://arxiv.org/pdf/1412.3182v1#page=13) · [Earlier general normal-ordering sums](https://arxiv.org/pdf/2607.11693v1#page=10)
- [Lean sources](lean/) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9b7cac6252c86af0105ffc1fbb7f54dcdccc59df/results/combinatorics-and-graph-theory/wimberley-q-harer-zagier-rook-refinement/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/fe5361994a2d89131a8307d82a07c5bfc8eed3cb/results/combinatorics-and-graph-theory/wimberley-q-harer-zagier-rook-refinement/note.pdf)

The Lean proof verifies all board, feasibility and occupancy conditions, rectangular and square identities as polynomial identities (including all singular and infeasible cases), both historical sum equalities, and the classical q=1 counts without additional mathematical premises. The normal-ordering comparison is contextual, not a separate formalized theorem. No firstness claim.
