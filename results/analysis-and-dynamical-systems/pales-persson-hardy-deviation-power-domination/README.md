# Hardy deviation means without power-mean domination (2004)

Note 835. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

For every real $H>1$, an explicit homogeneous concave deviation mean has the exact Hardy constant $H$, while for every $p<1$ the ratios to the power mean $P_p$ are unbounded over all finite positive vectors. This answers the proposed necessity in Páles–Persson's Open Problem 1 negatively. The sufficient direction is the classical Hardy inequality. The proof uses the established integral criterion of Páles and Pasteczka and a two-sided growth test for normalized deviation generators.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, p.525](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3390C97FE7E0C3FC07A3C1BAF1DE1394/S0004972700034778a.pdf/hardytype_inequalities_for_means.pdf#page=5)
- [Established Hardy-constant criterion, Theorem 3.4](https://arxiv.org/pdf/1710.02060v2#page=9)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/28cbf5a46920c3d67fb071cbca40ffd63378b171/results/analysis-and-dynamical-systems/pales-persson-hardy-deviation-power-domination/lean)
- [BibTeX](CITATION.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/cb3b22901371a3603cd2ac927da185cb4f94df72/results/analysis-and-dynamical-systems/pales-persson-hardy-deviation-power-domination/note.pdf)

The revised proof uses a simpler tail with explicitly integrable primitive rather than the earlier integrated-tail construction. Two previously established inputs are explicit in the formalization: the homogeneous deviation-mean criterion (used for the negative answer) and the classical power-mean Hardy inequality (used for the known sufficiency). Power-mean ordering, including zero and negative orders, is formally verified directly. Earlier Lean proofs of [power-mean ordering](https://github.com/TauCetiProject/TauCeti/blob/e64ed566728c4e89ca151f7a8d1f1a26e7f606d5/TauCeti/Analysis/MeanInequalities/PowerMean.lean#L317) and [positive-order Hardy–Landau inequality](https://github.com/73is37backwards/loose-ends/blob/fffe0da02e6ab33b70a01a6ceffaaf3e1b2190a4/problems/pasteczka_mixed_hardy/lean/Landau.lean#L195) are related ingredients, not dependencies or prior solutions of this mean construction.
