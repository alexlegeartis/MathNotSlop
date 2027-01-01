# Counting idempotent partial contractions of a finite chain (2018)

Note 2288. First published 29 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

An exact generating function counts all idempotent partial contractions by chain length, image size and domain size using independent anchored tails and a formal transfer matrix. It answers Zubairu and Bashir Ali's 2018 Question (2), including their 2021 height refinement. Setting the width to n gives the counts for full contractions; we do not count this specialization as a separate result. Other questions are outside scope. Rank-one counts and relative convexity already appear in the earlier work. The revised note distinguishes the printed Theorem 12 high-width rank-two formula from the source's own case counts; at n=4 the verified count is 26, not the printed 17. This is not a new counted historical result.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [2018 Question (2), p.379](https://doi.org/10.4314/bajopas.v11i1.60s) · [2021 p.240, height refinement](https://dergipark.org.tr/en/download/article-file/1307229#page=8)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/122928ed62d1b9747e317c925700143988a5f402/results/group-theory-and-algebraic-geometry/zubairu-bashir-partial-contraction-idempotents-enumeration/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/f1dc6426032d05d85892240556111e5ce3ea0c79/results/group-theory-and-algebraic-geometry/zubairu-bashir-partial-contraction-idempotents-enumeration/note.pdf)

No additional mathematical premises (A), 27 independently replayed modules. General polynomial/series identities and correctness of the recurrence are verified; totals n=0,…,5 and the n=4 printed discrepancy have explicit kernel numeral proofs, totals n=6,…,12 are `#eval` only. Separate two height distributions are diagnostic. Arithmetic operation complexity in prose is not a formal machine runtime theorem. No firstness claim.
