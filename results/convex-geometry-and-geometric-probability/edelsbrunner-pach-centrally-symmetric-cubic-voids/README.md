# Cubic voids from translates of a centrally symmetric body (2023)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

First published 26 December 2026 · Revised 31 December 2026

**Status:** Proof. **Significance:** ★★★★.

A single centrally symmetric convex body in $\mathbb R^3$ admits $N$ distinct translates enclosing between $N^3/128$ and $N^3$ voids for every $N\ge128$. This answers the [question of Edelsbrunner and Pach](https://arxiv.org/pdf/2310.14801v1#page=2). The revised proof uses an intersection of halfspaces in place of the [original convex hull construction](https://github.com/alexlegeartis/MathNotSlop/blob/27cb6dcf39eda737018e4a1293ba92a6de3f259c/results/convex-geometry-and-geometric-probability/edelsbrunner-pach-centrally-symmetric-cubic-voids/note.pdf).

- [Proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Bibliography](refs.bib)
- [Formal proof and replay instructions](https://github.com/alexlegeartis/MathNotSlop/tree/7bd2a456c9232c18fdf99132f87a8909026c0a8a/results/convex-geometry-and-geometric-probability/edelsbrunner-pach-centrally-symmetric-cubic-voids/lean)

The theorem `Void.edelsbrunner_pach` verifies the construction and both bounds with one explicit input, `Void.AlexanderNerve`. The paper derives this formula over $\mathbb F_2$ from the nerve theorem and Alexander duality. The topology is outside the formal proof.

From the repository root run `python3 tools/build_note.py results/convex-geometry-and-geometric-probability/edelsbrunner-pach-centrally-symmetric-cubic-voids/note.tex` to regenerate the numbered PDF with the shared style.
