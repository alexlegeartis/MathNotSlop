# The maximum directed girth of a pair-dominating graph (2016)

Note 127

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 15 December 2026; revised 1 January 2027

We prove that the greatest directed girth of an $n$-vertex digraph in which every pair has a common predecessor is of order $\log_2\log_2 n$, answering a question of Korándi and Sudakov (2016). More generally, if every set of $k$ vertices has a common predecessor, the maximum girth lies strictly above $\log_k\log_2 n-3$ and at most $2\lceil\log_k\log_2 n\rceil$ whenever $k\ge2$ and $n\ge2^{k^6}$. The lower construction is oriented and uses finite lists of colors to prevent short directed cycles; the upper bound follows from Korándi and Sudakov's directed-power argument. These estimates determine the order of growth, not the leading constant.

[Original question (Korándi and Sudakov, preprint p. 3)](https://arxiv.org/pdf/1602.01697v1#page=3) · [Published paper](https://doi.org/10.1016/j.jcta.2016.09.004) · [PDF](note.pdf) · [Proof](proof.md) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/357d1268a6baf1b2ed12b89eb1d3a059d07b4765/results/graph-theory/pair-dominating-girth/lean)

The bound holds for every $n\ge2^{k^6}$, in both arbitrary loopless and oriented digraphs. For $k=2$ this is the stated sufficient cutoff $2^{64}$, not a minimality assertion. The upper power-and-tournament method is due to the cited earlier authors; the matching order of the lower bound follows from the color-list construction. These estimates do not determine the sharp leading constant or exact maximum. Balister and Bollobás's blow-up method and earlier existence results are credited.

All twelve modules were independently replayed and the sixteen reported conclusions use only standard Lean axioms, covering exact constructions, cardinality, extrema and both integer bounds. Separate AI reviewers checked the source question, mathematical proof, prior results and the formal correspondence; this is not human peer review.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/8f1cf23b2755caefd39057f6e96e5ac9d9cc7645/results/graph-theory/pair-dominating-girth/note.pdf)
