# The Maximum Directed Girth of a Pair-Dominating Graph

**Area:** Graph theory.

**Question:** [Korándi and Sudakov (2017), immediately before Theorem 4](https://arxiv.org/pdf/1602.01697#page=3). How large can the directed girth of an $n$-vertex digraph be if each pair of vertices has a common predecessor?

**Result:** The largest possible girth is $\Theta(\log\log n)$. For every $n\ge 2^{64}$,
$$
\log_2\log_2 n-3 < g_2(n)\le 2\lceil\log_2\log_2 n\rceil .
$$

**Status:** Unconditional proof of the order of growth. Not formalized in Lean.

**Scope:** Every sufficiently large order, including oriented graphs with no opposite arcs. The same order of growth holds with a common predecessor required for every fixed number $k\ge2$ of vertices. The exact maximum and sharp leading constant remain undetermined.

**Background:** [Anbalagan et al. (2015)](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.78) established existence for arbitrarily large girth. The upper bound uses the power-and-tournament argument of [Korándi and Sudakov](https://arxiv.org/pdf/1602.01697#page=3), with rounding made explicit. The matching order of the lower bound follows from lists of reachable colors.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
