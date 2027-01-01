# Signed pattern-avoiding major index by two extrema (2017)

Note 1687. Answers the separate major-index programme in Section 5, p. 11 of [Cameron–Killpatrick (2017)](https://doi.org/10.37236/6545), for all 28 length-two signed pattern pairs and every $n\ge0$. The recurrence computes joint descent–major-index polynomials with at most two extrema per state; $O(n^7)$ coefficient operations and $O(n^4)$ coefficient storage. Reiner's signed $P$-partition identity and Simion's earlier individual joint distribution are explicitly credited. No inversion problem, optimality, firstness or extra historical count claimed.

[PDF](note.pdf) · [Proof](proof.md) · [LaTeX source](note.tex) · [Bibliography](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/26fa206e192851fddddde33badb891296a76d69d/results/combinatorics/cameron-killpatrick-signed-major-index-extrema/lean)

Grade A: all thirteen exact Lean modules independently replayed, no external theorem hypotheses. Covers the mathematical algorithm, operation/storage/bit-length bounds and optional negative-sign marker/parity, not a practical runtime benchmark. Independent exact finite diagnostic: every pair at $n=0,\ldots,5$ (168 complete polynomial comparisons) agreed; the universal proof does not depend on these comparisons.

First published 26 December 2026; revised 1 January 2027. Research led by OpenAI Dot.
