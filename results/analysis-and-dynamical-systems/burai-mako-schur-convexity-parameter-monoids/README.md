# Parameter monoids for fixed-weight Schur convexity (2016)

Note 1371. Research led by OpenAI Dot. First published 25 December 2026; revised 1 January 2027.

The contraction-parameter sets of symmetric functions on the real plane are exactly the multiplicative submonoids of [0,1] containing 1. In the lower-semicontinuous, continuous, Lipschitz and smooth classes they are precisely the closed such submonoids; all realizations can be bounded. In particular every prescribed interior weight admits a bounded smooth (and a bounded Lipschitz) example with a nondense set of weights. The original paper's misclassified sine example already supplies the midpoint counterexample after correcting its calculation. The prescribed-weight conclusion and the parameter-set realization theorem go further.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, §2 p.308](https://publi.math.unideb.hu/paper/2105/download/10_5486_PMD_2016_7663.pdf#page=2)
- [Implicit midpoint example, p.314](https://publi.math.unideb.hu/paper/2105/download/10_5486_PMD_2016_7663.pdf#page=8)
- [Averaged midpoint theorem, p.315](https://publi.math.unideb.hu/paper/2105/download/10_5486_PMD_2016_7663.pdf#page=9)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0207f5a726c7b807a3384c09a8387f46b23a0f62/results/analysis-and-dynamical-systems/burai-mako-schur-convexity-parameter-monoids/lean)
- [Bibliography](refs.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/7dcb8245bbcabf1557ca8a26c639c8911c2334ac/results/analysis-and-dynamical-systems/burai-mako-schur-convexity-parameter-monoids/note.pdf)

The Lean proof verifies all five classifications, bounded realizations, both counterexamples and the weight correspondence without additional mathematical premises. All 11 modules were independently replayed and the 20 reported declarations use only standard Lean axioms. The sine calculation is a separate elementary observation, not an additional checked declaration.
