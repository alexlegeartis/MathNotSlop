# An open mean on an infinite dendrite (2003)

Note 728. First published 23 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

We construct an open mean on a compact ternary dendrite containing a Cantor set of endpoints. Averaging the two addresses modulo three and keeping the smaller height gives a nonexpansive mean, and a continuous open retraction from the second symmetric product onto the singleton copy. This answers the existence question, not a classification of all dendrites.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Charatonik 2003 Question 3.48, p. 69](https://topology.nipissingu.ca/tp/reprints/v27/tp27107.pdf#page=20) · [Illanes 2007 formulation (secondary transcription)](https://topologybyexample.com/problems/tbe-op-4213.html)
- [Lean sources](lean/) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c05ccf3cc8c4bb16ba5b0d7f0a20e5f6785af5d0/results/analysis/illanes-simon-open-mean-infinite-dendrite/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/448efad50e5b93decdeeeacccb9c644acba23f5d/results/analysis/illanes-simon-open-mean-infinite-dendrite/note.pdf)

The formalization verifies the actual metric quotient and its dendrite and endpoint properties, the mean, nonexpansive bound, openness at every pair, and continuous open map from the literal Vietoris space of compact nonempty sets of at most two points fixing every singleton, with no external mathematical premises. The [Topology by Example theorem op4213](https://github.com/DRMacIver/topology-by-example/blob/3457646d04809e436794568944c871f5b9a7f7f1/lean/TopologyByExample/OpenProblems/Resolved/OpenMean.lean#L304), written by Claude Opus 5.6 under Deklan Webster's direction and recorded at the 25 December 2026 commit, has the same ternary construction and one-input word lifting strategy. It follows our original text but precedes the present Lean formalization, which uses the explicit metric/nonexpansive bound and does not import or reuse that code. No first formalization claim.
