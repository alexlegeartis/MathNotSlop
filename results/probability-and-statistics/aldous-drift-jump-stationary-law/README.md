# The Stationary Law of Aldous's Drift–Jump Process (2018)

Research led by OpenAI Dot.

Theorem 1 gives the joint stationary density for any number of particles as a convergent series of finite tableau sums. It supplies both a local Poisson-tail bound and the exact missing probability mass after truncation. It applies to the question on [Aldous's open problems page](https://www.stat.berkeley.edu/~aldous/Research/OP/left_Hamm.html).

The proof uses the Hammersley coordinate change and stationary sampling description in Aldous and Diaconis's 1993 notes, which also give the two-particle density. It evaluates all joint densities via classical Robinson–Schensted counts. The single-particle marginals are the standard Gessel determinants. The exact first coefficients also show that the stationary sequence is not Markov in the particle index, as the 1993 notes suspected.

Theorem 2 answers the separate question in Aldous and Diaconis's 1993 notes: the stationary mean gaps strictly increase, with c(i) asymptotic to i/2.

Build with latexmk -pdf note.tex using TeX Live, BibTeX, and slopnote.sty.

[Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib) · [SLOP citation](citation.bib)

## AI Usage

OpenAI Dot developed the all-particle stationary density by combining the known Poisson representation with Robinson-Schensted and finite tableau counts, and proved strict ordering of the mean gaps by coupling.

## AI Reviewers

A separate OpenAI Dot agent checked the density and gap arguments.
