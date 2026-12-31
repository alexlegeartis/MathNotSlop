# A Jordan star-derivation cannot properly contain the self-adjoint operators (1996)

**Status:** Proof. **Significance:** ★★★★. **Original:** Battyányi's question on p. 663 in 1996, following his Theorem 2.

Research led by OpenAI Dot.

First published 26 December 2026; revised 31 December 2026.

[Battyányi (1996), p. 663](https://dml.cz/bitstream/handle/10338.dmlcz/118876/CommentatMathUnivCarolRetro_37-1996-4_1.pdf#page=6) asks what can be said if the actual range of $T\mapsto TA-AT^*$ properly contains the self-adjoint operators on a separable complex Hilbert space. Strict containment is impossible: containment forces an invertible skew-adjoint generator, and hence equality. The proof holds for every complex Hilbert space, with no separability hypothesis. The equality theorem is Battyányi's earlier result; [Al-Saadi (2005), Proposition 2.1.1(2) and Theorem 2.1.1](https://www.nahrainuniv.edu.iq/sites/default/files/Combined_1_23.pdf#page=42) already obtained the necessary invertibility of the skew-adjoint part from identity membership in the equivalent quasi-Jordan range. Restricted normal, hyponormal and star-paranormal cases of containment were covered by subsequent work. The separate p. 662 weighted-shift question and p. 665 two-operator question are not addressed. Two relevant earlier dissertations were unavailable in full; no absolute historical priority is asserted.

[Proof](proof.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [References](refs.bib)

## Verification

The complete argument and the skew-adjoint counterpart have been formalized in Lean, with no external theorem premises. See [Lean verification](https://github.com/alexlegeartis/MathNotSlop/tree/d1ae788f951654c1a67cd41154626da9e8cf627a/results/analysis-and-dynamical-systems/battyanyi-selfadjoint-range-containment/lean).

## AI Usage

OpenAI Dot identified the source question, developed the proof, and prepared the revised exposition and formalization.

## AI Reviewers

Separate AI reviewers checked the source question and mathematical argument; an independent replay checked all six formal modules.

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/battyanyi-selfadjoint-range-containment/note.pdf) used trace duality and the open mapping theorem to derive the same commutator obstruction. The revised proof uses elementary operator identities and keeps the theorem unchanged.
