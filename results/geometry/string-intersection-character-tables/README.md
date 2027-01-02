# The string intersection property and character tables (2006)

Note 383. Alexey Kravatskiy. Research led by OpenAI Dot. First published 22 December 2026; revised 2 January 2027.

[Schulte–Ivić Weiss, Problem 24 (2006), arXiv v1 p.16](https://arxiv.org/pdf/math/0608397v1#page=16) asks whether the intersection property of a specified generating string of involutions is determined by its character table or other group-algebra invariants. We construct two rank-three strings in the same actual finite group \(\operatorname{PSL}_2(\mathbb F_{13})\times C_2\) with identical corresponding conjugacy classes and adjacent product orders \((6,14)\), but opposite intersection properties. Thus no invariant of the unmarked group algebra, even with those additional marked class/order data, determines the outcome. This is not a question about whether an abstract group admits some string C-group representation.

With the actual marked generators, the real regular representation gives an exact affirmative test: for the zero projections \(P_I,P_J,P_{I\cap J}\), the intersection equality is equivalent to
\[
\operatorname{tr}(P_IP_J)\operatorname{tr}(P_{I\cap J})
=\operatorname{tr}(P_I)\operatorname{tr}(P_J).
\]
One comparison per nonsingleton contiguous interval suffices by the classical end-parabolic criterion of [McMullen–Schulte, Prop. 2E16(a), p.55 (2002)](https://doi.org/10.1017/CBO9780511546686), as also restated in [De Saedeleer–Leemans–Mulpas, Prop. 5.1 and folklore Lem. 5.1, arXiv v1 p.7](https://arxiv.org/pdf/2212.12563v1#page=7). The latter appeared in *Journal of Algebraic Combinatorics* 59(2):393–411 (2024), [DOI](https://doi.org/10.1007/s10801-023-01291-x). The criterion is proved internally in the revised note, not assumed. This is an exact finite test using the regular representation of dimension \(|G|\), not a complexity result in terms of a succinct group description. No firstness claim.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib) · [Citation](CITATION.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/e136d35f12f0e3d34bac0f1856b55b186425891a/results/geometry/string-intersection-character-tables/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/string-intersection-character-tables/note.pdf) · [First repository PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b41b0e14010485d59d99a5a96032db0963889ca/results/geometry/string-intersection-character-tables/note.pdf)

**Grade A, modified route.** All nineteen accepted exact modules independently replayed and 47 named axiom reports standard-only. Actual group, exact finite numeric witnesses, generation, same marked classes and adjacent orders, opposite IP, actual faithful representation, PSD and unique zero projector, trace identities and general interval test verified. The final theorem interfaces discharge the end-parabolic criterion internally and have no external mathematical premise. Bounded prior checks did not identify an exact earlier solution/formalization; no exhaustive absence or firstness claim.

**AI Usage:** OpenAI Dot developed the two marked strings and the trace test, including the revised direct end-parabolic argument, finite calculations and Lean formalization.

**AI Reviewers:** Separate OpenAI Dot review reconstructed the proof, checked the exact primary question and earlier criterion, and independently replayed all nineteen accepted Lean modules. This is AI review.
