# An Explicit Monotone Coupling for Nested Determinantal Projections

**Question.** [Lyons (2003), Section 10](https://rdlyons.pages.iu.edu/pdf/bases.pdf#page=38), asks for a natural or explicit monotone coupling in the setting of his [Theorem 6.2](https://rdlyons.pages.iu.edu/pdf/bases.pdf#page=18): nested subspaces on a finite coordinate set.

**Answer.** An exact sampler chooses a coordinate by its conditional probabilities, assigns both sets a common bit sampled from the upper law, and updates the two kernels. The random choice of coordinate preserves the lower law because the lower set has fixed size. For nested projections the sampler has cubic arithmetic cost and quadratic storage. Dilation gives a sampler for arbitrary ordered positive contractions in finite dimension.

The separate Question 10.1 asks for a prescribed law of the difference. A four-site example shows that this sampler does not in general supply that additional marginal.

[Proof (PDF)](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex) · [Exact check](check.py)

Run `python3 check.py` to verify every branch of 84 rational test cases and the four-site example. The checker uses exact fractions and no third-party packages. It enumerates small cases for validation, not for the sampling algorithm.

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026
