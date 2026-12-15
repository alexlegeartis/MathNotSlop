# Simultaneous power tests for rational functions on abelian varieties

**Problem.** Let nonzero rational functions on an abelian variety over a number field be evaluated on a translate of a given finitely generated subgroup. Can we decide all multiplicative relations and all power conditions by a single finite partition, independent of both the product exponents and the powers?

**Answer.** Yes. We compute a partition by Boolean combinations of lattice cosets. On each part the lattice of prime valuations is constant, and a homomorphism to a finitely generated abelian group tests every product for equality to one and for being an $m$-th power in the field, for every $m\ge2$. For each fixed product the list of values integral outside any prescribed finite set of primes is finite and computable.

**Scope.** The abelian variety need not split into elliptic curves. The functions may depend on all factors and their divisors need not be smooth. We do not assume independent generators or a dense orbit. The same uniform statement would be false on a torus.

**Status:** Proof via reduction to [OpenAI's effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271) and the [finite-map theorem on semiabelian varieties](https://opensmallproblems.github.io/notes/semiabelian-specialization-galois-groups/). Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
