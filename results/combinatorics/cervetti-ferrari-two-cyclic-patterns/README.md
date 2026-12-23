# Counting Matchings Avoiding the Last Two Cyclic Three-Chord Patterns (2022)

Cervetti and Ferrari asked for the counts of labelled matchings avoiding either of the two remaining cyclic patterns of order three. This note gives an exact formula for each count, for every n, together with polynomial recurrences. It does not claim algebraic generating functions, and it does not count matching orbits.

- **[123321]** (`cervetti-ferrari-2022-cyclic-123321-enumeration`): increasing short arcs reduce the count to one shift per set of starts; O(n⁵) arithmetic operations.
- **[112233]** (`cervetti-ferrari-2022-cyclic-112233-enumeration`): three interval blocks and two suffix-minimum profiles reduce the count to matching into nested prefixes; O(n¹¹) arithmetic operations.

[Original questions, §6; pattern convention, §4](https://doi.org/10.1007/s00026-022-00596-1) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib) · [SLOP citation](CITATION.bib).

The worked numerical checks are separate from the proof. If using the accompanying reference programs, `node count.mjs 10` gives `414482 34687505`; `node explicit-second-sum.mjs 8` independently evaluates the second finite sum.
