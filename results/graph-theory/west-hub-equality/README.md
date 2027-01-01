# When the Hub Number Equals the Connected Hub Number (2007)

Note 461. Research led by OpenAI Dot. First published 22 December 2026; revised 1 January 2027.

For finite connected simple graphs, the hub number differs from the connected hub number exactly when there exists a hub consisting of two or three threads for which two explicit bounded-size tests fail. In that case every minimum hub has this form, and three components can be necessary. The characterization gives polynomial-time recognition without computing either optimum. It extends the earlier equality results for particular graph classes and differs from the known recognition of equality between the connected hub and connected domination numbers.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, REGS 2007, Problem 1](https://dwest.web.illinois.edu/regs/hubno.html)
- [Prior augmentation bound and connected thread lemma](https://doi.org/10.1016/j.ipl.2008.05.022)
- [Co-comparability graphs](https://doi.org/10.1016/j.tcs.2014.12.011)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/2406d1f2db77d62e357df9df42e49398286a5f47/results/graph-theory/west-hub-equality/lean)
- [Bibliography](refs.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/4fa237fe6921d0857005c51b4dde756928ca0791/results/graph-theory/west-hub-equality/note.pdf)

The Lean formalization verifies the exact source characterization on actual finite connected simple graphs, every-minimum assertion, sharp family for arbitrary leaf-class sizes at least two, and soundness, completeness and cardinality bounds of the candidate enumerations. There are no additional mathematical assumptions. All 17 modules were independently replayed successfully; the 18 reported declarations use only standard Lean axioms. The polynomial traversal costs are established in the prose proof, not a certified runtime analysis.
