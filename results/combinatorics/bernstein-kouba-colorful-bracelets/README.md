# Colorful bracelet enumeration with arbitrary palettes (2019)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Result

An explicit sum over color-permutation cycle types and divisors of $n$ gives the number of cyclically proper bracelet structures of length $n$ with at most $c$ interchangeable colors, modulo rotations and reflections. This evaluates the bracelet count throughout the range $c\ge4$ in Bernstein and Kouba's 2019 question. The earlier exact necklace enumeration by Andrew Howroyd (OEIS A327396, October 2019) and the earlier finite four-color bracelet counts of Lundow and Markström (2008) are credited; no first computation of those counts or general graph-coloring orbit theorem is claimed.

Original source: Dennis S. Bernstein and Omran Kouba, *Counting colorful necklaces and bracelets in three colors*, Aequationes Mathematicae 93(6):1183–1202, 2019, [Section 7, p. 18 (arXiv)](https://arxiv.org/pdf/1901.10703v2#page=18), [doi:10.1007/s00010-019-00645-w](https://doi.org/10.1007/s00010-019-00645-w).

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the cycle-type fixed-word calculation and the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the mathematical argument, the exact source formulation, and the related literature. The review identified the earlier four-color bracelet counts and the additional enumerative context; these attributions have been incorporated. This review is not a Lean formalization or human peer review.

No Lean formalization is claimed.
