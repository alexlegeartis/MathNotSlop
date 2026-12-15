# Computing the geometric exceptional locus in strong Bombieri–Lang

**Problem.** Given a projective pair of log general type, can one compute its exact geometric exceptional locus and effectively list the points in [Theorem C](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L436-L460)? The arithmetic exceptional set supplied by Theorem A need not be the geometric one.

**Answer.** Yes. Over a presented finitely generated field of characteristic zero we compute the union of the boundary and all positive-dimensional subvarieties that are not of log general type relative to it. Over number fields we make the bounded-degree height inequality effective outside this exact set. Over each specified finitely generated extension we list all integral sections on the geometric open for a given model, and all rational points there if the boundary is empty.

**Method.** Finite certificates decide bigness of log adjoints. A computable hypersurface cutoff turns the geometric proof into a recursion on families. Finally, finitely many evaluations of bounded degree determine rational sections by linear interpolation.

**Scope.** We return a positive rational lower bound for the uniform slope $\tau$, not its exact value. The algorithms are termination results without a complexity bound. The qualitative geometric and arithmetic theorems are due to OpenAI.

**Status:** Proof via reduction to the cited preprints on [Vojta and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L370-L460), the multivariate Witt zero estimate, minimal models and log abundance. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
