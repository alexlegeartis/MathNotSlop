# Monotone recursive Hermite–Hadamard bounds (2017)

Note 2066. First published 27 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

For actual smooth functions on the closed interval [0,1], nonnegative derivatives from order three onward and the pointwise growth condition $f^{(j+1)}\le2f^{(j)}$ imply weak nesting of both of Steven G. From’s recursive Hermite–Hadamard bounds at all positive depths. A second sufficient endpoint test follows. For finite positive measures supported on a common closed exponent interval and arbitrary quadratic additions, there is a sharp common support cutoff $\Lambda_*\in(0,\sqrt{40})$ determined by the first upper comparison; every single larger exponential violates that comparison. This answers From’s Remark 2.2, not his prior bound-validity theorem, and does not claim support necessity for individual mixtures, convergence, all-functions classification, strict improvement or the separate reflected comparison.

- [Original question, Remark 2.2, p. 12](https://ajmaa.org/searchroot/files/pdf/v14n1/v14i1p10.pdf#page=12)
- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/77b360335536b689c561827b7a8dd2222c931f95/results/analysis/from-monotone-hermite-hadamard-bounds/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/from-monotone-hermite-hadamard-bounds/note.pdf)

Grade A: all eleven exact frozen modules independently replayed and twenty-one Main axiom reports standard-only. No external mathematical theorem premise beyond the standard library. The source endpoint formulas, actual iterated within-derivatives of smooth functions, both nesting tests, unique cutoff, and actual finite positive mixture with arbitrary quadratic part are checked. The proof replaces Grönwall and the general power-series quotient comparison with two half-interval estimates, a first-step fourth-derivative comparison and elementary later-step inequalities. The original source's already established validity of the bounds is credited, not reproved in Lean. No firstness claim.
