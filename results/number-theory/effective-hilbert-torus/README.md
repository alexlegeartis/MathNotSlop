# Effective Hilbert irreducibility on finitely generated subgroups of a torus

**Problem.** [Zannier (2010)](https://arxiv.org/pdf/1001.3079#page=4) asked whether $(2+i)^n+(2-i)^n+1$ is a square in a fixed number field for only finitely many integers $n$. More generally, when does polynomial specialization on a multiplicative subgroup preserve irreducibility?

**Answer.** The entire set of indices in Zannier's example is finite and computable. For a Zariski-dense subgroup parametrized by $\mathbb Z^s$ and a polynomial satisfying the pullback condition, the exceptional indices form a computable finite union of lower-rank lattice cosets. There are $O(N^{s-1})$ in $[-N,N]^s$, with optimal exponent. This gives the density-one conclusion of [Bary-Soroker, Garzoni and Matei (2025)](https://doi.org/10.1007/s00209-025-03717-7) without GRH, using the effective truncated Vojta inequality from OpenAI's preprint.

**Scope.** The algorithm describes all rational lifts under finite maps to a split torus over a number field, even for singular sources and nondense subgroups. It uses [Kawamata's structure theorem](https://www.numdam.org/item/CM_1981__43_2_253_0.pdf#page=20) and [OpenAI's effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271). No running-time bound or numerical enumeration of Zannier's example is given.

**Status:** Proof via reduction. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
