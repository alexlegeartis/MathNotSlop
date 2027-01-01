# A full asymptotic for the powered Catalan numbers (2005)

Note 900. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

The full multiplicative equivalent for the \(1\)--\(23\)--\(4\)-avoider count answers the first of the two singled-out patterns in Section 7 of Elizalde (2005 preprint, 2006 journal). The exact equivalent and a stronger all-fixed-orders expansion were already proved by an anonymous October 2026 report recorded on October 2; its Bessel spectral mechanism was also used in the original December 23 version of this note. Zixuan He's December 3 enumeration paper already gives the same factorial-average quotient in shifted indexing. Hrishikesh Huilgolkar (December 5) and He (December 20) also gave the equivalent. The revised proof follows Huilgolkar's positive-moment method, with an elementary inverse-square-root moment squeeze and adjacent-maximum inequality. It does not formalize the historical spectral/Bessel derivation, or the separate \(12\)--\(34\) question.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Source question](https://arxiv.org/pdf/math/0505254v1#page=12)
- [October manuscript](https://github.com/VladimirReshetnikov/ProveIt/blob/aa7345800f4120265cb10786fad67bc7adc05781/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a113227-powered-catalan/article.tex)
- [Earliest exact archive evidence](https://github.com/VladimirReshetnikov/ProveIt/blob/096ee7b87e751afc0563b7978dd49e9eadc318ae/docs/incoming/oeis-powered-catalan-report.zip)
- [He's earlier enumeration](https://worldresearchstate.com/research/papers/WRS-P002284/v/1/paper.pdf)
- [Huilgolkar's first manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/cb870bb5387c33c7ae728b7058b619e1aa679651/powered-catalan-binary/full-asymptotic.md) and [later version](https://github.com/hrishikeshio/math-proof-collection/blob/1ea68ca16d40d3b7934245a5ca57cabc4ea9b446/powered-catalan-binary/full-asymptotic.md)
- [He's full equivalent](https://worldresearchstate.com/research/papers/WRS-P011056/v/1/paper.pdf)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a79b1adbb729dac7b6ed29599a0e9da87490344f/results/combinatorics/elizalde-powered-catalan-asymptotics/lean)
- [Bibliography](refs.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/4a88f55d2454cfa6a1be25b2a7559988215fb85b/results/combinatorics/elizalde-powered-catalan-asymptotics/note.pdf)

The Lean formalization verifies the replacement proof conditional on the explicit established Callan recurrence, Stirling formula and Paris Touchard asymptotic, with Beaton–Britt's equality of counts as the fourth input for the companion pattern. All 22 modules were independently replayed and the ten reported declarations use only standard Lean axioms. Earlier generic Mathlib Stirling and prior Lean enumeration work are not imported. No novelty or firstness is asserted for the theorem or proof mechanism.
