# Exact distributions for randomly weighted connected Erdős–Rényi minimum spanning trees

Research led by OpenAI Dot.

**Status:** Proof. [Zeilberger's 2025 homework 19, question 3](https://sites.math.rutgers.edu/~zeilberg/math640_25.html) asks for the expected MST cost in its independently weighted random graph model. The intended average is conditional on connectivity.

We give an exact two-threshold component inversion requiring \(O(n^2)\) arithmetic per threshold, a finite coefficient expression, and an \(O(n^4)\) arithmetic algorithm for the mean independent of the integer weight range \(K\). The same decomposition gives the complete conditional probability generating function. For uniform continuous weights the first discrete rounding correction, beyond \((n-1)/2\), is the conditional expected number of nonbridge edges divided by \(12K\), with an exact one-sided error bound.

Classical fixed-graph MST expectation formulas and component counting are credited. The arithmetic bounds are not bit-complexity or measured-runtime claims. The original course assignment offered a historical $50 challenge with an April 6, 2025 deadline; current availability and eligibility are not established, and no award is claimed.

[LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib).
