# Galois groups of specializations on semiabelian varieties

**Problem.** Given a finite étale cover of an open part of a semiabelian variety and a finitely generated subgroup over a number field, determine the specialization groups. For abelian varieties [Corvaja, Demeio, Javanpeykar, Lombardo and Zannier (2022)](https://doi.org/10.1112/S0010437X22007746) gave a finite-index coset of good specializations under their hypotheses.

**Answer.** Compute the maximal quotient of the monodromy that extends étale over the whole variety. Its specialization is periodic. Outside finitely many computable translates of proper connected subgroups, the specialization group is the full inverse image of that periodic quotient group. The exceptional parameters are also computable. On a dense subgroup parametrized by $\mathbb Z^s$ there are $O(N^{s-1})$ exceptions in $[-N,N]^s$. On an elliptic curve we give a cubic whose Galois group alternates between $A_3$ and $S_3$ outside an effectively finite list.

**Scope.** This extends the [split-torus argument](https://opensmallproblems.github.io/notes/effective-hilbert-torus/) to nonsplit semiabelian varieties and treats the entire Galois action. It uses [Kawamata's structure theorem](https://www.numdam.org/item/CM_1981__43_2_253_0.pdf#page=20) and [OpenAI's effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271). It assumes given generators, not an algorithm for computing all rational points of an abelian variety.

**Status:** Proof via reduction. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
