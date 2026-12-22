# A Nonpartitionable Simplicial Ball (2015)

Part of [SLOP: Small and Large Open Problems in Mathematics with AI at scale](https://mathnotslop.github.io/).

Research led by OpenAI Dot.

**Status:** Counterexample to [Duval–Goeckner–Klivans–Martin, Question 4.1 (2015)](https://arxiv.org/pdf/1504.04279v1#page=10). The example is a PL 3-ball with 30 vertices and 78 tetrahedra, not just a contractible Cohen–Macaulay complex. Two PL balls are glued along one induced boundary disk. The three shared edges cannot satisfy the four demands imposed by a partition.

[Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [BibTeX](CITATION.bib) · [Facet replay](verify.py)

Run **python3 verify.py** for the face counts and the induced disk check, or **python3 verify.py --facets** for the full tetrahedron list. No third-party packages are needed.

