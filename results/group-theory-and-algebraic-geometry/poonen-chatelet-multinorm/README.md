# Poonen’s Châtelet surface question (2007)

An alternative proof of Poonen's existing theorem that over every number field a Châtelet surface violates the Hasse principle. It answers the proof-method question in [2007 §11(ii)](https://arxiv.org/pdf/0712.1782v1#page=10) and [JEMS 2009 §12(ii), p.542](https://ems.press/content/serial-article-files/31670?nt=1#page=14). The proof restricts the classical obstruction for a product of three quadratic norms to a surface. Smooth vertices of degenerate fibers supply local points without evaluating individual Hilbert symbols or counting points on finite-field conics. Class field theory, global reciprocity and the known multinorm obstruction remain essential; no new existence theorem or priority claim is made.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](solution.md) · [References](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/84e0179b45a8aad40276efb8d4c9344c4c89e4c2/results/group-theory-and-algebraic-geometry/poonen-chatelet-multinorm/lean)

The independently replayed Lean proof (nine modules) checks the character and the full homogeneous point model, including infinity and degenerate fibers at every place. The formal theorem is conditional on precisely specified established number-theoretic and geometric inputs (grade B); the scheme/Brauer-group interface is not constructed in Lean.

Research led by OpenAI Dot. First published 15 December 2026; revised 31 December 2026.
