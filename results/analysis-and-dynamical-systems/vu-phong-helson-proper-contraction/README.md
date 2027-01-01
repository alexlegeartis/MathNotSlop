# Proper contractions with Helson spectrum and no strong decay (1997)

Note 1601. First published 26 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

We give a negative answer to both strong-stability clauses of Vũ Quốc Phóng's Problem 1. On a separable infinite-dimensional reflexive complex Banach space, the invertible contraction and its adjoint strictly decrease every nonzero norm, but nonzero orbits never tend to zero in norm; they tend weakly to zero at both ends. The entire spectrum is a Helson subset of the unit circle. The separate invariant-subspace question is not addressed.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Original Problem 1, p. 422](https://matwbn.icm.edu.pl/ksiazki/bcp/bcp38/bcp38125.pdf#page=22) · [DOI](https://doi.org/10.4064/-38-1-401-426)
- [Lean sources](lean/) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/14ddf8e707378170ceb770ca050caafae1e69aa7/results/analysis-and-dynamical-systems/vu-phong-helson-proper-contraction/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/2aeb530cd95aaadf614e25acf22b079ebe0450f1/results/analysis-and-dynamical-systems/vu-phong-helson-proper-contraction/note.pdf)

The formalization verifies the complete stated counterexample from six explicit established mathematical premises: Körner's pseudofunction result in reflected-coefficient form, the complex c₀ dual representation, the Krein–Šmulian hull theorem, the DFJP gauge construction, a Wiener local reciprocal, and Helson-nullness. The revised proof retains the classical interpolation mechanism (including the already established invariant operator lift in DFJP Lemma 1(viii)), replaces the old cyclic-span and support-equality argument with the full separable interpolated space and direct spectral inclusion, and verifies the graph norm and strictness on both dual sides. No claim of first formalization.

The [earlier Markdown proof](https://github.com/alexlegeartis/MathNotSlop/blob/2aeb530cd95aaadf614e25acf22b079ebe0450f1/results/analysis-and-dynamical-systems/vu-phong-helson-proper-contraction/proof.md) also asserted a companion characterization of general compact sets $E_0$ supporting a nonzero pseudofunction via containing the spectrum of an invertible, doubly power-bounded, proper contraction and adjoint on a nonzero separable reflexive space, with two-sided weakly null orbits. This assertion was not in the original paper PDF or TeX. It is not restated as a theorem in this revision and is not Lean-verified here.
