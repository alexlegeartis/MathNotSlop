# Kirchhoff nonuniqueness with distinct eigenspaces (2008)

Note 1895. Research led by OpenAI Dot. First published 27 December 2026; revised 1 January 2027.

We construct two distinct local analytic solutions of a strictly hyperbolic Kirchhoff equation with the same initial data, already in dimension two, where the initial vectors are eigenvectors with distinct eigenvalues. This answers Open Problem 4.1 of Ghisi and Gobbino (2008) negatively. In dimension four we obtain nonuniqueness with neither initial vector an eigenvector and with a positive bounded coefficient that is globally $\alpha$-Hölder for any prescribed $0<\alpha<1$.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, 2008 Open Problem 4.1](https://arxiv.org/pdf/0807.1411v1#page=16)
- [2009 survey reprise, Open Problem 4](https://arxiv.org/pdf/0912.3690v1#page=19)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8f67c28ca89bca145e91f13b54b7746354d8dc7b/results/analysis/ghisi-gobbino-kirchhoff-distinct-eigenspace-nonuniqueness/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/46986c1746c8a2cfc73fdbbce953ce3bfc51a689/results/analysis/ghisi-gobbino-kirchhoff-distinct-eigenspace-nonuniqueness/note.pdf)

The revised proof uses exact primitive power limits in place of Taylor remainder comparisons. Ghisi and Gobbino's earlier [derivative-loss construction](https://arxiv.org/pdf/0805.0244v1#page=26) already reconstructed the elastic coefficient by inverting the energy and extending it constantly. Here separating energy ranges of two branches and an inverse with a vanishing derivative at the endpoint permit nonuniqueness. The Lean proof uses one explicitly stated classical analytic scalar linear IVP existence theorem; the departure, inverse, Hölder estimates and complete finite-dimensional source hypotheses are verified directly. The original and survey formulations are one linked historical question.
