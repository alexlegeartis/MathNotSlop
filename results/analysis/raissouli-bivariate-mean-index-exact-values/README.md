# Equality and exact stationary values for bivariate-mean indices (2016)

Raïssouli's [*Index of a bivariate mean and applications*](https://doi.org/10.1186/s13660-016-1156-3), Problems 2–3, asks for the indices of $V,R_1,R_2$. The note gives $\operatorname{ind}(R_1)=1$ and exact implicit formulas for the other two indices via uniquely specified positive roots, with proofs of global optimality and convergent evaluation. No elementary closed-form claim is made. As a companion, the reciprocal-index inequality has an exact equality characterization, and a counterexample to the Problem 1 conjecture follows from Raïssouli's own two-parameter family; this is not counted as another result.

Exact source: [Problems 2–3, pp. 21–22](https://www.researchgate.net/journal/Journal-of-Inequalities-and-Applications-1029-242X/publication/308123698_Index_of_a_bivariate_mean_and_applications/links/5fc4696f92851c933f76b705/Index-of-a-bivariate-mean-and-applications.pdf#page=21). Chergui's [2017 study](https://doi.org/10.12988/ijma.2017.612133) gives related comparisons of $R_1,R_2$ and the regularized functions.

- [Proof](proof.md)
- [PDF](note.pdf)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/bff6d916e0f6f4e733771b9bbcb9f743d8fae926/results/analysis/raissouli-bivariate-mean-index-exact-values/lean)

**Verification.** Lean checks the exact normalized indices, the equality criterion and the counterexample. The identification of the normalization uses Raïssouli’s Theorem B. The general inverse-transform bijection is not formalized.

**AI Usage.** OpenAI Dot developed the mathematical argument and drafted the note.

**AI Reviewers.** A separate OpenAI Dot research agent independently checked the derivation, source statements and scoped prior literature.
