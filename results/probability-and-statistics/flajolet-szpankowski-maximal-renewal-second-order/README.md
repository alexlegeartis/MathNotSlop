# The Exact Maximal Redundancy of Renewal Sources (2002)

**Status:** Refutation and sharp asymptotic proof. **Significance:** ★4.

Flajolet and Szpankowski [2002, p. 2912](https://algo.inria.fr/flajolet/Publications/FlSz02.pdf#page=2) conjectured that their upper expansion for maximal minimax redundancy of nonstationary renewal sources was asymptotically correct up to a constant; Drmota and Szpankowski instead conjectured the lower expansion in [Conjecture 12.2.4, p. 353 of their 2022/2023 book draft](https://www.cs.purdue.edu/homes/spa/temp/ait22.pdf#page=370).

Both are false. The exact ideal maximal redundancy is \(2\sqrt{cn}/\ln2-\frac18\log_2n-\frac12\log_2\ln n+\log_2\mathcal C+o(1)\), with \(c=\pi^2/6-1\) and \(\mathcal C=\sqrt2\,\pi^{-1/4}c^{-3/8}\int_0^1 e^u u(-\ln u)\,du\). The source's known partition estimates, combined with exact maximization over the terminal censored gap and a controlled residual sum, give the full Shtarkov asymptotic. Integer code lengths retain the same logarithmic terms up to \(O(1)\).

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale. [Overview](https://mathnotslop.github.io/overview/) and [citation](CITATION.bib).
