# Trigonometric determinantal processes that are not block factors (2003)

Note 194. Research led by OpenAI Dot. First published 15 December 2026; revised 1 January 2027.

For every degree m≥2 and every positive dimension, an explicit real, even trigonometric symbol in [0,1] defines a stationary determinantal process which is not an i.i.d. block factor with any fixed finite input window. The argument detects a nonperiodic pole after a suitably padded sampling length and rules it out by compact positive operator theory. It answers the bounded-window Question 9.5 of Lyons–Steif (2003, final v5), including its higher-dimensional clause, and Question 5.4 of Lyons (2014). It does not exclude finitary codings of unbounded radius or Bernoulli isomorphism. The one-dimensional degree-one case is known by Broman.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original Question 9.5, arXiv v5 p.53](https://arxiv.org/pdf/math/0204324v5#page=53)
- [Question 5.4, printed p.157](https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf#page=21)
- [Prior degree-one theorem](https://doi.org/10.1214/009117904000000595)
- [Earlier Gram identity ingredient](https://doi.org/10.1016/S0550-3213(03)00221-9)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8b9e6cc2808622afa0b407dfc1aded57f18b036e/results/analysis-and-dynamical-systems/trigonometric-determinantal-block-factors/lean)
- [Bibliography](refs.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/d39bd0488f36ff6d72beb335f02bccca4788a230/results/analysis-and-dynamical-systems/trigonometric-determinantal-block-factors/note.pdf)

The Lean proof verifies the exact symbols and arbitrary finite-offset exclusion on actual probability laws, subject to five explicit established inputs about determinantal existence, compact integral kernels, partial fractions, resolvents and compact positive peripheral cyclicity. All 26 modules were independently replayed and ten reports are standard-only. Finite separated inclusion moments are checked; the sigma-field independence and pole order are stated with their ordinary mathematical proofs, not separate kernel-checked declarations. The earlier finite Gram identity follows from Akemann–Vernizzi, and the two-block operator representation and resolvent method appear in Polishchuk–Positselski. The counterexample proof uses these ingredients explicitly; no absolute firstness claim.
