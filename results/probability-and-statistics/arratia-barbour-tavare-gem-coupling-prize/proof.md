# Proof outline

Starting from the natural common-uniform coupling, operate on disjoint pairs of successive cycle steps. Swap two equal-probability rectangles in the underlying uniforms while keeping both continuous residuals and the final discrete residual unchanged. The conditional discrete two-step transition law is preserved exactly, and the swap strictly decreases the discrepancy on each exchanged rectangle. An explicit two-step warmup reaches the profitable regime with a uniform positive probability throughout a logarithmic number of blocks. Summing the expected savings contradicts the conjectured optimal lower coefficient. See [note.tex](note.tex) for the complete proof.

## Related work

[Gnedin (2026)](https://doi.org/10.1007/s11083-026-09743-2) addresses a different assertion in the 2006 paper, concerning infinite size-biased order types. [Haddad and Koukoulopoulos (2025)](https://doi.org/10.5802/jep.317) settle Arratia's conjecture on the coupling of sorted prime factors of a random integer. Neither result addresses the leading cost coefficient for age-ordered permutation cycles studied here.


## Formal verification

The full refutation is checked in Lean 4.29.0, including a direct proof of the natural-cost limit (no external mathematical premise). See [ABT.lean](lean/ABT.lean) and [proof-to-Lean crosswalk](lean/README.md).
