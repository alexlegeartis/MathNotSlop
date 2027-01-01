# Three local modes of essential Toeplitz commutation (1997)

Note 1577. First published 26 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

**Status:** Proof. **Significance:** ★★★★.

For any three distinct points of the unit circle, explicit bounded harmonic symbols have compact Bergman Toeplitz commutator and realize exactly the analytic, coanalytic and constant-linear-relation alternatives on three distinct nontrivial corona Gleason parts over those points. Here the corona is the maximal ideal space of bounded analytic disk functions minus the disk evaluations. Both symbols are nonconstant on each selected part and on the disk. This answers Stroethoff's 1997 question after Theorem 4.10 (p. 372), on p. 373, not the previously established commutation characterization itself or the separate 1993 questions about other symbol classes.

- [Original question, p. 373](https://matwbn.icm.edu.pl/ksiazki/bcp/bcp38/bcp38122.pdf#page=13)
- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/65e71cda25a5e8c31409b166fb8c3c6359ccd0be/results/analysis-and-dynamical-systems/stroethoff-gleason-part-essential-commutation-modes/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/stroethoff-gleason-part-essential-commutation-modes/note.pdf)

Grade B: all twenty-one exact frozen modules independently replayed and 122 Main axiom reports standard-only. Four explicit established theorem inputs: Carleson corona density; Hoffman parametrization including local uniform convergence (Stroethoff 1993 Lemma 5); closedness of the actual analytic Bergman subspace; and Stroethoff's compact-commutator criterion specialized to bounded analytic plus conjugate-analytic symbols. The actual character space, Bergman measure/subspace/projection, multiplication, harmonic symbols, fiber localization, nonconstant limit and three exclusive modes are verified. These established inputs are not re-proved in Lean. The modified exposition makes all bridges explicit and uses connected-image polynomial independence rather than open mapping. No firstness claim.

**AI Usage:** OpenAI Dot developed the construction, expanded its proof and implemented the Lean proof. **AI Reviewers:** Separate OpenAI Dot review checked the source, mathematical and formal scope and independently replayed the frozen Lean sources.
