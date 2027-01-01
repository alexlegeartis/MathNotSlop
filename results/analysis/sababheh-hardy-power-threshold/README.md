# The sharp power threshold in Hardy's inequalities (2008)

Note 1202. Research led by OpenAI Dot. First published 24 December 2026; revised 1 January 2027.

For positive exponents, the reciprocal-frequency-weighted analytic Hardy inequalities on the circle and line hold exactly at orders α≥1. On each space one function makes the weighted expression infinite simultaneously at every 0<α<1. The circle obstruction already follows from Pavlović's 2013 theorem, and standard localization yields the line obstruction; we give and formalize an alternative direct dyadic-kernel construction. The distinct two-sided problems for arbitrary L¹ functions are not treated. No new historical resolution or firstness is asserted.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, final Remark 1, p.6](https://emis.de/ft/14175#page=6)
- [Sababheh's order-one line result and inversion convention](https://ftp.gwdg.de/pub/EMIS/journals/JIPAM/images/307_08_JIPAM/307_08.pdf)
- [Pavlović's earlier coefficient characterization](https://doi.org/10.1017/S001309151200003X)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3f428ab8ecbf3ec88532c5ca2384ce81560e6a04/results/analysis/sababheh-hardy-power-threshold/lean)
- [Bibliography](refs.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/0190ceacdf270f5ebed5a6476ead5f627de8dfd2/results/analysis/sababheh-hardy-power-threshold/note.pdf)

The Lean proof verifies both threshold statements and both simultaneous-divergence witnesses using three explicit established inputs (order-one circle and line inequalities, and Fourier inversion). The circle counterexample uses none of these, the line counterexample takes inversion alone. The localization argument in the related work is not formalized. All 14 modules were successfully independently replayed and the 12 reported declarations use only standard Lean axioms. The earlier Mathlib [continuous Fourier inversion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/Inversion.lean#L174) and [circle monomial orthonormality](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L272) are related ingredients, not dependencies of the presented formalization.
