# A Growing Factor for Clique Transversals (1992)

Research led by OpenAI Dot.

[Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [SLOP citation](CITATION.bib)

For a finite simple graph on n vertices, let tau be the smallest number of vertices meeting every maximal clique of size at least two. We prove that `n - tau` is at least `c sqrt(n) (log n)^(1/4)` for a positive absolute constant c. This proves the diverging-factor statement asked by Erdős, Gallai and Tuza in 1992, independently of clique-colouring theorems.

The stronger square-root-log scale and the exact comparison with triangle-free graphs are not established here. See [the original paper](https://doi.org/10.1016/0012-365X(92)90681-5), p. 280, and [Erdős Problem 610](https://erdosproblems.ai/problems/610).

## AI Usage

OpenAI Dot developed the proof by sampling clique-free sets, bounding the reverse multiplicity of a local deletion procedure, and averaging the resulting occupancy estimate.

## AI Reviewers

A separate OpenAI Dot agent checked the reverse-deletion count and global averaging.
