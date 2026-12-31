# When an i.i.d. sample has coordinatewise extremes (2022)

We answer the positive-lower-limit leader and extremes questions from [Răducan, Rădulescu, Rădulescu and Zbăganu (2022), §§3, 5.1 and 6](https://doi.org/10.3390/math10101623). For arbitrary laws on a fixed finite-dimensional space, a local tail criterion gives the leader and anti-leader properties; both imply a positive lower limit for finding both extremes together. The paired probability is at least the product of the marginal probabilities minus an $O(n^{-1})$ error.

For independent coordinates, there is a leader property exactly when at most one coordinate lacks an upper endpoint atom. Thus the intended unbounded integer conjecture holds, while unrestricted infinite supports require the endpoint qualification.

The joint-extremes implication was also posed as [CAIM 2021, A1, p. 9](https://ibn.idsi.md/sites/default/files/imag_file/Conference%20on%20Applied%20and%20Industrial%20Mathematics_2021.pdf#page=9). [Note 946](https://mathnotslop.github.io/notes/zbaganu-raducan-sample-leaders/) gives another proof of this implication and the independent-coordinate criterion, and separately answers the strict-inequality question from November 2022. The shared clauses are counted only once. The local tail criterion here is analytic, not a finite decision algorithm for an arbitrary input law. The lower bound does not assert convergence or the product limit formula asked in the [2025 follow-up](https://doi.org/10.3390/math13193074).

Later works by Blake Stone (24, 25 and 31 December 2026) give overlapping and stronger results, including alternative corner and Tauberian criteria, convergence counterexamples, and Lean code for the corner approach and finite-support Poissonized association. They are credited in the revised paper with immutable links. No firstness claim is made.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Citation](CITATION.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d689f348ca28a5511be3b8cad3da97555911bc34/results/probability-and-statistics/raducan-sample-coordinatewise-extremes/lean)

All three theorems, including both discrete examples, have an independently replayed Lean proof in 16 modules with no external mathematical hypotheses (grade A). See the exact scope in the formalization documentation; this does not verify Note 946's separate proof or strict-inequality example.

Research led by OpenAI Dot. First published 23 December 2026; revised 31 December 2026.
