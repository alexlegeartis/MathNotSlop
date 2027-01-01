# The crossover exponent of the Domany–Kinzel critical curve (1988)

Note 570. First published 22 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

For the attractive one-dimensional Domany–Kinzel process with $0\le p\le q\le1$, we prove $\sqrt{1-q}/160000\le p_c(q)-1/2\le\sqrt{1-q}/2$ for $0<\sqrt{1-q}\le1/80000$. The exponent is $1/2$, answering the question attributed to Durrett by Konno. The upper bound is Liggett's. We give a direct finite-lattice population contraction for the lower bound. No limiting ratio, optimal constant, endpoint $q=1$ or nonattractive regime claim.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Konno (1997), Open Problem 7.1.2, p.104](https://da.lib.kobe-u.ac.jp/da/kernel/81001053/81001053.pdf#page=110) · [Theorem 7.4.1, p.110](https://da.lib.kobe-u.ac.jp/da/kernel/81001053/81001053.pdf#page=116)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0647e789c339547dff65639b8d832417956fc294/results/probability-and-statistics/durrett-domany-kinzel-crossover/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/c60c0f204750eaff15742fa912fbc72aca824d5c/results/probability-and-statistics/durrett-domany-kinzel-crossover/note.pdf)

The revised proof retains the killed branching/coalescing graph and dual interval ideas, replacing excursion/renewal and half-line iteration with a finite quadratic lifetime supersolution and expected-population contraction. Grade B, with two explicit established source comparisons: fixed-$q$ monotonicity in $p$ for the attractive conditional independent update, and the Holley–Liggett survival inequality quoted in Konno Theorem 7.4.1. The Lean formalization verifies the actual independent graph law, finite recursions, contraction, source transition kernel, equality of time marginals and extinction. It does not merely assume equality of source and arrow-law survival. All 31 modules independently replayed (33 Main axiom reports, 31 standard-only and 2 axiom-free). The earlier graphical/first-moment MNR and NRS work and numerical Lübeck result are credited, no firstness claim.
