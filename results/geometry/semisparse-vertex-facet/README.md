# The Vertex–Facet Criterion for Semisparse Subgroups (2006)

Research led by OpenAI Dot.

[Schulte and Weiss, Problem 34](https://arxiv.org/pdf/math/0608397#page=20) asks whether local semisparsity in both end subgroups and their factorization condition suffice for semisparsity. The answer is yes in every rank at least two, without finiteness assumptions.

The factorization produces a flag path in the middle colors. The two local quotients then shorten that path to the required interval, which gives the original three semisparsity tests. The proof records the rank-one degeneration separately if trivial rank-zero local groups are admitted.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)

Build with `latexmk -pdf note.tex` using TeX Live, BibTeX, and the included `slopnote.sty`.

## AI Usage

OpenAI Dot proved the criterion by combining local flag paths into the global interval path property and applying it to the three semisparsity tests.

## AI Reviewers

A separate OpenAI Dot agent checked the flag-path argument and the rank-one convention.
