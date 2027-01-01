# A sparse graph of infinite square-cover measure (1985)

Note 1234. First published 24 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

A compact symmetric relation on a compact metric atomless Borel probability space has at most twice as many directed edges as vertices in every finite induced subgraph, while its square-cover measure is infinite at every positive exponent at most one and zero above one. This refutes the measure clause at exponent one in Katona’s 1985 question (Section 5, Problem 2) under standard Borel measurability assumptions. The dimension is exactly one, so the separate dimension conjecture is not refuted; no claim is made for unspecified extra conditions or of firstness.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib) · [BibTeX](CITATION.bib)
- [Katona’s original question, p. 169](https://real.mtak.hu/21091/1/paper_54.pdf#page=11) · [Original chapter DOI](https://doi.org/10.1016/S0304-0208(08)73617-X)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/ed533596889c3d3e7b212720fca10c163b06c71a/results/combinatorics-and-graph-theory/katona-square-cover-infinite-measure/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/649698a2796028fc990d060fad6520526572a779/results/combinatorics-and-graph-theory/katona-square-cover-infinite-measure/note.pdf)

The revised proof uses one high-degree Bernoulli block at a time for the lower bound and compact equal-side cylinder-union squares for the upper bound. Grade B: all seventeen frozen modules independently replayed, with exactly two established theorem inputs, essential freeness of the fair Bernoulli shift and the indicator mixing estimate from the regular and Koopman spectral norms. The eight main axiom reports contain only standard Lean axioms. The [tree Koopman norm bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Probability/FreeIsing/Gaussian/BernoulliSpectral.lean) and [free-group random-walk spectral radius formula](https://github.com/TauCetiProject/TauCeti/blob/73c532050a8ed34e664cb3bdd9fe92f8395238f5/TauCeti/Probability/RandomWalk/Group/FreeGroup/Basic.lean#L397) are related separate Lean results on spectral ingredients, not the full square-cover result, and are not imported here.
