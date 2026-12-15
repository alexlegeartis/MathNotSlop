# The Bipartite Minimum-Degree Threshold for Edge Connectivity

**Area:** Graph theory  
**Problem:** What is the leading term above $k$ in the least minimum degree forcing a $(k+1)$-edge-connected subgraph of a finite simple bipartite graph? This refines [Krone's Theorem 6](https://arxiv.org/pdf/2508.07997v5#page=11) and the [unrestricted asymptotic](https://github.com/alexlegeartis/OpenSmallProblems/tree/main/results/combinatorics-and-graph-theory/minimum-degree-edge-connectivity-threshold).  
**Answer:** The excess degree is asymptotic to $c\sqrt{k\log_2 k}$, where $c$ is determined by a finite-sequence variational formula and $\sqrt{7/12}\le c\le\sqrt e/2$. It is strictly smaller than the unrestricted coefficient $1$.  
**Status:** Proof of the limit, computability and strict gap. A finite search gives certified two-sided bounds to arbitrary precision; we do not report a numerical optimum.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
