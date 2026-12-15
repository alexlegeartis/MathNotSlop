# The Order of Graphs of Criticality at Least Three

**Area:** Graph theory  
**Problem:** [Mader (2002), Conjecture 4.3](https://doi.org/10.1006/jctb.2002.2129), stated in [Kriesell, Conjecture 3.10](https://arxiv.org/pdf/1101.2357#page=9). Is the order of every $3$-critically $k$-connected graph $O(k^{3/2})$?  
**Answer:** Yes. More generally, for $\ell\ge3$ the order is at most $1000 k^{\ell/(\ell-1)}$, and for fixed $\ell$ it is at most $(1+o(1)) k^{\ell/(\ell-1)}$. The exponent is sharp.  
**Status:** Proof for deletion of arbitrary sets of at most $\ell$ vertices, not the different notion requiring the deleted set to induce a connected subgraph.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)

## Sharp leading coefficient

The [supplement](supplement/solution.md) ([PDF](supplement/note.pdf)) constructs graphs of order (1+o(1)) k^(ℓ/(ℓ−1)) for every fixed ℓ ≥ 3 and every sufficiently large k, matching the upper coefficient. It uses projective polarity, cliques over absolute points and degree completion that preserves the required neighborhoods.
