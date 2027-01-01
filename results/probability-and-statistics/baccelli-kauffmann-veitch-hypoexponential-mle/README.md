# Unrestricted maximum likelihood for sums of exponentials (2009)

Note 806. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

For an iid sample from a sum of any fixed positive number of independent exponentials, the global maximum likelihood estimator over all positive rates exists eventually almost surely and every global maximizer is strongly consistent after sorting the rates. This answers Baccelli, Kauffmann and Veitch's unrestricted two-stage iid consistency question, not the dependent-sampling problem. At two equal true rates, the gap has the stated fourth-root limit and an exact eventual criterion for all fitted ties; their probability tends to one half.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, p.83](https://www.normalesup.org/~kauffman/publi/bkvErlang.pdf#page=25)
- [Boundary likelihood projection, Self–Liang pp.605–606](https://www.stat.cmu.edu/~brian/763-2015/week06/papers/self-liang-1987.pdf#page=2)
- [Compact uniform strong law, Nguyen et al., Appendix A.2](https://arxiv.org/pdf/2502.03846v2)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/139aca7581031b74198b7844b63073d4e07d1331/results/probability-and-statistics/baccelli-kauffmann-veitch-hypoexponential-mle/lean)
- [BibTeX](CITATION.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a6575deb222c66bb4f30d04b5a0bccf5c212c2ae/results/probability-and-statistics/baccelli-kauffmann-veitch-hypoexponential-mle/note.pdf)

The revised proof provides explicit uniform feasible local curvature and an exact finite-sample score identity. Its formalization has explicit established probability inputs for the product exponential law, convolved density normalization and transforms, strong laws, one-sided likelihood projection and distributional convergence rules. The two-rate distributional claims are for measurable eventual-global choices; existence of such a measurable choice is justified in the paper but that selection construction is not formalized. See the reproduction note for the precise inputs and related earlier Lean results.
