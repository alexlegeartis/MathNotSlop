# Borg's Weak Conjecture at Rank Four (2013)

The rank-four result now also has a [proof of Borg’s strong form](../borg-strong-rank-four/), which uses the weak theorem below.

**Status:** Proof for rank four. Arbitrary finite hereditary families with minimum facet size at least eight are allowed. Higher ranks and the strong form are not resolved here.

## Statement

Let H be a finite family closed under taking subsets, and suppose all its maximal members have size at least eight. Let F be a nonempty pairwise-intersecting family of four-element members of H with no point common to all its sets. There is a family of at least the same size, with the same properties, in which every set contains at least one of two fixed points. This proves [Borg's Conjecture 2.2](https://www.um.edu.mt/library/oar/bitstream/123456789/49117/1/Non_trivial_intersecting_uniform_sub_families_of_hereditary_families.pdf#page=5) for rank four.

## Proof and verification

- [Preprint (PDF)](note.pdf), including the proofs in Appendices A–E
- [Main text](00-manuscript.md) and [guide to the appendices](INDEX.md)
- [Nine exact verifiers](verify), with their reductions and certificate specifications in [Appendix F.1–3](appendices/F1-3-verifiers.md), [F.4](appendices/F4-verifiers.md), and [F.5](appendices/F5-verifier.md)

Run `sh verify_all.sh` with Node.js. To rebuild the PDF from source, run `sh build_pdf.sh` with Python 3, Pandoc and pdfLaTeX. A separate reviewer independently generated the maximal triple systems and checked the local comparisons and finite reductions. This is a written proof with finite exact computations, not a Lean formalization.

Posted by Alexey Kravatskiy. Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems. Assisted by OpenAI Dot with GPT‑6.3 Astra (Max); independent AI review by GPT‑6.3 Astra (Max).
