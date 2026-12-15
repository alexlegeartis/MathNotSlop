# Squarefree portraits of rational maps over number fields

**Problem.** [Ghioca, Nguyen and Tucker (2017 online, Theorem 1.8)](https://doi.org/10.1017/S0305004117000500) ask when the reduction of a wandering orbit can have exact preperiod $m$, exact period $n$, and valuation one for the difference of the two coinciding iterates.

**Answer.** For finite endpoints, two tests on the first five levels of the inverse trees are necessary and sufficient outside a computable rectangle. They give the earlier existence statement and allow an extra case at infinity. For example, $z\mapsto z+1/z$ has no finite fixed point, but every sufficiently large preperiod occurs with period one.

**Scope.** The rectangle is uniform in the starting point for fixed field, map and excluded places. Within it the exact exceptions are computable for each given orbit. The proof also gives a uniform asymptotic for the sum of the logarithmic weights of the primes. It uses [OpenAI's effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271) as an external theorem.

**Status:** Proof via reduction. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
