# Which laws are distributions of unique posterior quantiles?

Kolotilin and Wolitzky (2024, footnote 6, printed p. 1403) asked for the exact set of distributions implementable with a unique posterior quantile, not merely its closure. [Original question](https://economics.mit.edu/sites/default/files/inline-files/quantiles.pdf#page=5).

For arbitrary prior and target laws on a compact real interval, the answer is two cut-mass tests with carefully specified strictness and a bilateral support condition. A prior atom counts as mass on both sides. The boundary convention matters even for uniform priors. The proof reserves a small local part of a coupling, completes the remainder by the authors’ weak matching theorem, then mixes the plans to force unique conditional quantiles.

This completes the exact interface left by prior finite-bin and density theorems; it does not assert uniqueness of the implementing experiment. One historical question.

AI usage: OpenAI Dot derived the local coupling, endpoint treatment and countable synthesis. A separate OpenAI Dot review audited the strict cuts, marginal feasibility, mixture and exact primary scope. No human or Lean verification is asserted.

[Proof](proof.md)
