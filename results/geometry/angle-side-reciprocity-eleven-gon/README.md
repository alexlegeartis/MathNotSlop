# An eleven-gon refutes Auroux’s minimum-12 conjecture (1996)

Note 369. First published 22 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

A strictly convex equilateral eleven-gon realizes the angle pattern **AABACBCAABB**, but no convex equiangular eleven-gon has this side-length pattern, allowing cyclic shifts, reversal and renaming. This refutes the proposed minimum of twelve, as Auroux's 1996 conjecture is reported by Grünbaum in his 2006 manuscript (p. 3). The true minimum is not determined. The original 1996 paper and closest located 2011 survey could not be inspected in full; no priority or historical open-status claim is made.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib) · [BibTeX](CITATION.bib)
- [Grünbaum’s 2006 manuscript, Conjecture 2 and next paragraph, p. 3](https://faculty.washington.edu/moishe/branko/20%20years%20DCG/My%20favorite%20conjectures.pdf#page=3) · [2011 survey metadata](https://zbmath.org/1281.51017)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/fc406adb0521a0b7af1b35bb4a608807ed830c69/results/geometry/angle-side-reciprocity-eleven-gon/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/angle-side-reciprocity-eleven-gon/note.pdf) · [First repository PDF](https://github.com/alexlegeartis/MathNotSlop/blob/d1a6a8a2c925cb6de4e411573f7bfbbcf55421a4/results/geometry/angle-side-reciprocity-eleven-gon/note.pdf)

The revised proof retains the same eleven-gon pattern, center, matrix, box and support-line argument, with an explicit root-of-unity factorization and scalar secants. Grade A: all fourteen frozen Lean modules independently replayed, no external theorem premises, eleven standard-only Main axiom reports. The exact [original certificate checker](check_certificate.py) is preserved unchanged; running `python3 check_certificate.py` checks the narrower original Taylor/derivative intervals and cyclic difference count, not the revised explicit rational table, which is covered by the Lean proof. Build the revised paper with the included `slopnote.sty` and `slopplain.bst`, `pdflatex`, `bibtex note`, and two more `pdflatex` passes.
