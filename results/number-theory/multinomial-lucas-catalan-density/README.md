# Almost-all integrality of multinomial Lucas–Catalan numbers (2023)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 1 January 2027.

**Historical status: alternative proof of an earlier result.**

We prove a power-saving bound on the number of nonintegral multinomial Lucas–Catalan numbers for each fixed order and each $\Delta$-regular Lucas sequence, giving an alternative weighted-digit proof of Cera Da Conceição’s 2023 conjecture. The conjecture and a stronger power-saving theorem had already been proved and formalized in the formal-math-studies project on 20 December 2026, before the first version of this note.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/5631197a2b7357c57108c79e84dc8a7d5ec4dd88/results/number-theory/multinomial-lucas-catalan-density/lean)

Original question: Cera Da Conceição, [Conjecture 28, p. 25 (2023)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf#page=25). Earlier exact density argument: [trureturing issue 19837](https://github.com/the-omega-institute/trureturing/issues/19837), current proof body, with [21 October experiment](https://github.com/the-omega-institute/trureturing-experiments/tree/bd5fab907d784006c70c9aaf8f65019dbbda4cd3/docs/reports/cera-da-conceicao-2023-lucasnomial-catalan-conjecture-28); its individual proof-text revisions are not dated. Earlier stronger theorem and Lean: [formal-math-studies, 20 December 2026](https://github.com/richcfno1/formal-math-studies/tree/f54f3848c7b429b990f7742e7a46260f62c0108b/studies/lucas-multinomial-catalan-density).

## Verification

The accompanying Lean formalization verifies the exact density and real-cutoff power saving. Its one explicit established input is the prime-rank valuation theorem [Cera Da Conceição (2023), §4 and Proposition 13(2)–(3)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf), with hypotheses checked above. All twelve modules were independently replayed; twenty-two axiom checks report only standard Lean axioms. The earlier formal-math-studies Lean project [formal-math-studies (2026)](https://github.com/richcfno1/formal-math-studies/blob/f54f3848c7b429b990f7742e7a46260f62c0108b/studies/lucas-multinomial-catalan-density/writeup/main.md) already contains [the exact conjecture and simultaneous density](https://github.com/richcfno1/formal-math-studies/blob/f54f3848c7b429b990f7742e7a46260f62c0108b/studies/lucas-multinomial-catalan-density/lean/CeraResult.lean#L74) and [the stronger power-saving theorem](https://github.com/richcfno1/formal-math-studies/blob/f54f3848c7b429b990f7742e7a46260f62c0108b/studies/lucas-multinomial-catalan-density/lean/Saving.lean). Source and reported audit checked, not imported or replayed here; no first-formalization claim.

## AI Usage

OpenAI Dot developed the weighted-digit argument, checked the historical sources and prepared its matched formalization.

## AI Reviewers

Separate AI reviewers checked sources, proof and formal coverage, independently replaying all twelve modules. This is not human peer review.
