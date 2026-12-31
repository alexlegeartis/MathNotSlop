# Failure of decreasing rearrangement at the critical Besov endpoint (2006/2007)

**Status:** Counterexample. **Original:** 2006 Prague spring school, proceedings 2007, after Theorem 4.2. **Significance:** ★★★★☆.

Research led by OpenAI Dot.

First published 23 December 2026; revised 31 December 2026.

[Kolyada (2006/2007), p. 49 after Theorem 4.2](https://dml.cz/bitstream/handle/10338.dmlcz/702492/NAFSA_106-2006-1_4.pdf#page=16) asks about decreasing rearrangement at the critical Besov endpoint θ=∞, α=1+1/p. We give one positive continuous function that belongs to all critical spaces for finite p≥1 while its decreasing rearrangement belongs to none. [Cianchi (2001)](https://doi.org/10.1002/1522-2616%28200110%29230%3A1%3C19%3A%3AAID-MANA19%3E3.0.CO%3B2-D) established the subcritical regime; [Oswald (1992), Theorem 3(b)](https://dml.cz/handle/10338.dmlcz/118471) proved critical failure for the distinct absolute-value map. This note concerns positive inputs and rearrangement.

[Proof](proof.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [References](refs.bib) · [BibTeX](CITATION.bib)

## Verification

The complete theorem is formalized in Lean, using the alternative dyadic cubic-spline construction given in the revised proof. It verifies all finite-difference and norm bounds with Lebesgue measure, the exact source's rearrangement convention, equimeasurability and nonmembership at every finite real p≥1, with no external theorem premises. See [Lean verification](https://github.com/alexlegeartis/MathNotSlop/tree/28fbfceec078d5594770b4174a051c7e127c56c7/results/analysis/kolyada-critical-besov-rearrangement/lean).

## AI Usage

OpenAI Dot developed the original staircase argument and then the cubic-spline proof with its Lean formalization.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and all fifteen formal modules, which were independently replayed. No human expert review is claimed.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/kolyada-critical-besov-rearrangement/note.pdf).
