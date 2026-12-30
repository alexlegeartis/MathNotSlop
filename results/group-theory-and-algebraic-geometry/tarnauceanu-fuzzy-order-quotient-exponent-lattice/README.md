# The Lattice of Fuzzy Orders Need Not Be a Divisor Sublattice (2014)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Marius Tărnăuceanu, [*On the converse of Fuzzy Lagrange's Theorem*](https://doi.org/10.3233/IFS-131115), *Journal of Intelligent & Fuzzy Systems* 27(3) (2014), 1487–1490, Section 4, [p. 1490](https://www.math.uaic.ro/~martar/pdf/articole/articol%2062.pdf#page=4), asks about the image of the fuzzy-order map $O:FL(G)\to L_n$:

> What can be said in general about $\operatorname{Im}(O)$? Does form it a sublattice of $L_n$?

The author also asks about injectivity and monotonicity. The same question appears in [arXiv:1502.04779v1, p. 7](https://arxiv.org/pdf/1502.04779v1#page=7).

## Result and scope

For a finite group, the set of fuzzy-subgroup orders is precisely the set of exponents of its normal quotients. The image is a finite lattice in the divisibility order, with join given by the least common multiple and meet by an explicit power-subgroup operation. It is not necessarily a sublattice of the lattice of divisors of the group order: a metabelian group of order 294 has fuzzy-order image {1, 2, 3, 6, 14, 21, 42}, which omits the greatest common divisor of 14 and 21. This answers the image-sublattice question posed by Tărnăuceanu in 2014. The accompanying injectivity and monotonicity questions are explained under his fuzzy-subgroup convention.

The relative-order identity is known, and normalized antitonicity appears in [Moya Padilla (2016), Theorem 3.1.3, p. 44](https://www.scribd.com/document/379257638/MOYA-PADILLA-Victor-Hugo-pdf). The residual result is the power-subgroup characterization of the quotient-exponent lattice and the explicit failure of ambient gcd closure.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the original question and the related literature within the stated scope. No formalization or human review is claimed.
