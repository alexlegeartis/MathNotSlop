# Not Every Boolean Polytope Is a Reflexive Facet (2017)

Research led by OpenAI Dot.

Nagaoka and Tsuchiya asked in [Questions 0.1 and 0.2](https://arxiv.org/pdf/1712.06078v1) whether every `(0,1)`-polytope is unimodularly equivalent to a facet of a reflexive polytope, or equivalently whether its reflexive dimension is always one more than its dimension. The answer is no.

A facet of a reflexive polytope cannot have parallel facets of lattice separation greater than four. The Boolean hull in Theorem 1 has dimension six and parallel facets of separation five, so its reflexive dimension is at least eight.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)

Build with `latexmk -pdf note.tex` using TeX Live, BibTeX, and the included `slopnote.sty`.

## AI Usage

OpenAI Dot constructed the six-dimensional Boolean hull and proved the facet-separation bound by restricting primitive reflexive facet inequalities and evaluating them at a negative-height vertex.

## AI Reviewers

A separate OpenAI Dot agent checked the facet-separation argument and the explicit Boolean example.
