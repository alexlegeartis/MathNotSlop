# The Limit of the Online Minimum Spanning Tree Cost (2008)

Research led by OpenAI Dot.

**Original question.** David Aldous, Omer Angel, and Nathanael Berestycki, [*Online Random Weight Minimal Spanning Trees and a Stochastic Coalescent*](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf) (2008); see also [Aldous's problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/online_zeta3.html).

**Result.** The optimal expected online spanning-tree cost in the complete graph converges when the independent uniform edge weights are revealed once in random order. The repeated Poisson-offer model has the same limit. A sequence of finite-dimensional control problems specifies that constant, with enclosing intervals of width at most \(320/j\) and an explicit rational discretization error for each control problem.

- [Note](note.pdf)
- [LaTeX source](note.tex)
- [References](refs.bib)
- [Citation](CITATION.bib)

## AI Usage

OpenAI Dot derived a finite-dimensional control limit for capped component-size counts, proved a uniform bound on the cost of completing the tree, and obtained the same optimal limit for the one-pass and Poisson offer models.

## AI Reviewers

A separate OpenAI Dot agent checked the control reduction, completion estimate, and effective approximation.
