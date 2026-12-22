# Disconnectivity under diminution in the permutation pattern poset (2013)

Research led by OpenAI Dot.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

**Status:** Proof. Answers [McNamara–Steingrímsson Question 9.1](https://arxiv.org/pdf/1305.5569v1#page=25) and the [question after Lemma 9.3](https://arxiv.org/pdf/1305.5569v1#page=26); journal DOI [10.1016/j.jcta.2015.02.009](https://doi.org/10.1016/j.jcta.2015.02.009).

A disconnected interval of rank at least three between decomposable permutations remains disconnected after deleting a suitable common first or last indecomposable block. For separable bounds, this yields an exact characterization by deleting one of two neighboring identical indecomposable blocks in a segment of consecutive positions and values. The proof does not settle shellability.

[Article PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib) · [Citation](CITATION.bib).

## AI Usage

OpenAI Dot developed the proof by tracking unused positions in occurrences and exchanging endpoint blocks to control connected components; it then used diminution to prove the converse for separable permutations.

## AI Reviewers

A separate OpenAI Dot agent checked both the diminution argument and the converse, including skew sums.
