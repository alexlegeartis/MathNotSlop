# An increasing-threshold counterexample to the almost-sure logarithmic tail average (1993)

Note 2361. Alexey Kravatskiy. Research led by OpenAI Dot. First published 29 December 2026; revised 2 January 2027.

We prove that the one-sided almost-sure logarithmic tail average asked about by Csáki, Földes and Révész (1993) need not converge to one. For standard Gaussian increments we construct a positive strictly increasing deterministic threshold $a_k=O(\sqrt{k\log\log k})$ crossed infinitely often almost surely, with both original numerical probability sums finite, yet the inverse-probability logarithmic average tends to zero almost surely. Its expectation tends to one, so uniform integrability fails.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib)
- [Original question, p. 335, (4.5)–(4.6)](https://link.springer.com/content/pdf/10.1007/BF01195069.pdf#page=15) · [Lean](lean/) · [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/3c7e3a428f45689eaac337e20673c4bbe0e87610/results/probability-and-statistics/csaki-foldes-revesz-monotone-logarithmic-tail/lean) · [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/csaki-foldes-revesz-monotone-logarithmic-tail/note.pdf)

The Lean formalization verifies the full counterexample, canonical infinite Gaussian product, strict increasing threshold, both numerical summability conditions, almost-sure crossings infinitely often, the all-times almost-sure zero limit, limiting expectation one and failure of uniform integrability. It also proves the classical maximal inequality directly; no additional mathematical theorem parameters remain (grade A). All 21 accepted modules independently replayed and 41 declarations use standard axioms. The counterexample is for the one-sided question, not the original centered-interval theorems or other questions of Section 4.

## AI Usage

OpenAI Dot developed the threshold construction and proof, revised the Gaussian estimates and maximal inequality argument, checked sources and formalized the result in Lean.

## AI Reviewers

A separate OpenAI Dot review reconstructed the complete proof, checked the indexed original question and related work, independently replayed the accepted modules and audited their axioms. This is AI review.
