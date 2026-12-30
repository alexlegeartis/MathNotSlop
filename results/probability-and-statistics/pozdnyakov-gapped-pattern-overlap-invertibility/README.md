# Nonsingularity of the overlap matrix for gapped patterns (2008)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Result

Pozdnyakov's reduced overlap matrix for the first occurrence of a two-box gapped pattern is always nonsingular. This proves his 2008 Remark 4.1 conjecture and gives uniqueness of the solution of his linear system. The proof uses a signed kernel vector, the zero-capital identity for a stopped martingale, and a triangular matching system for maximal-length templates. It also covers the source's discounted matrix and its additional suffix marking. Previously known waiting-time distribution algorithms and ordinary exact-word overlap results are not claimed as new.

Original source: Vladimir Pozdnyakov, *[A note on occurrence of gapped patterns in i.i.d. sequences](https://doi.org/10.1016/j.dam.2007.08.026)*, Discrete Applied Mathematics 156(1):93–102, 2008, Remark 4.1, [author's manuscript p. 6](https://vladimir-pozdnyakov.github.io/papers/gap1.pdf#page=6).

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the kernel-vector and first-entrant triangularity argument and prepared the mathematical exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the terminal-payoff identity, the stopped-martingale and triangularity arguments, and the relevant prior work. The review identified the earlier conditional compressed method and ordinary discounted-matrix results, which are credited in the note. This review is not a Lean formalization or human peer review.

No Lean formalization is claimed.
