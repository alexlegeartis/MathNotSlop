# Near-perfect congruent partitions: connected and disconnected pieces (2010)

Alexey Kravatskiy. Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Original question:** R. Nandakumar, [“Congruent Partitions” of Polygons: A Short Introduction](https://arxiv.org/pdf/1002.0122v3#page=2), §2 item 5, 31 July 2010. Can the uncovered area be made arbitrarily small with a prescribed number of congruent, possibly nonconvex polygonal pieces?

**Result:** With connected interiors, the answer is no: every scalene triangle has a positive uncovered-area bound for two congruent pieces, independent of their complexity. If disconnected pieces are allowed, every bounded polygon admits arbitrarily good packings for every number of pieces.

**Scope:** This answers the near-perfect approximation question in item 5 under both readings of connectedness. It does not settle the broader optimization or exact-dissection questions in TOPP #73. No Lean formalization is claimed.

- [Proof](solution.md)
- [Article PDF](note.pdf)
- [TeX source](note.tex)

**AI Usage:** OpenAI Dot (Astra 6.3, Max reasoning) developed the proof, checked sources, and drafted the note.

**AI Reviewers:** An independent OpenAI Dot pass checked the isometry cases, polar cover, and disconnected construction.

Revision (22 December 2026): the PDF includes an elementary translation lemma in place of the Brouwer input and clarifies the distinct point-contact relaxation. The original theorem and date are unchanged.

