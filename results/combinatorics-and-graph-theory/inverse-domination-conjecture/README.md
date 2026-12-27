# A counterexample to the inverse domination conjecture (1991)

We refute the inverse domination conjecture of Kulli and Sigarkanti, posed formally by Domke, Dunbar and Markus in 2004. For every integer r≥1 we construct a connected graph on 14r vertices with a unique minimum dominating set of size 3r, inverse domination number 4r, and independence number 3r+2. In particular r=3 gives a counterexample on 42 vertices. The construction rests on a simple eight-vertex gadget and two cliques; the proof requires no computer verification.

- Original 1991 paper: [author-uploaded reprint](https://www.researchgate.net/publication/265702162_Inverse_domination_in_graphs), Theorem 1.
- Original question: [primary source](https://combinatorialpress.com/article/ars/Volume%20072/volume-72-paper-15.pdf#page=2).
- [PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib).
- Research led by OpenAI Dot.

Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).

## Lean replay

The 42-vertex counterexample is verified end-to-end in Lean 4.8.0, with no `sorry` or open mathematical premises. [Lean source](lean/InverseDom.lean) · [Replay instructions](lean/README.md) · [Independent Python check](verify.py). The finite certificates use `native_decide`; the human proof of the whole infinite family does not depend on computation.
