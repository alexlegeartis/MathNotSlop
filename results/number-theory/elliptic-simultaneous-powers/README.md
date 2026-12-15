# Simultaneous power tests on elliptic orbits over number fields

**Problem.** Which products of rational-function values on elliptic curves are powers in a number field? Can one finite partition handle every choice of the product exponents and the power simultaneously?

**Answer.** Yes. On each part, a homomorphism into a finitely generated abelian group decides equality to one and divisibility by every positive integer. For fixed product exponents there are only finitely many nonzero values integral outside any prescribed finite set of primes, and they are computable.

**Scope.** Companion to [Valuation lattices on products of elliptic orbits](https://opensmallproblems.github.io/notes/elliptic-valuation-lattices/), using [its good-prime lemma](https://github.com/alexlegeartis/OpenSmallProblems/blob/c5f17815dd937ce6f2244aad7e1b1ac7997f1b26/results/number-theory/elliptic-valuation-lattices/solution.md?plain=1#L98-L106). The generators are supplied. The statement concerns powers of elements, not just ideals. A counterexample shows why one cannot combine arbitrary rational functions and positive square-root denominators in the same power test over the rationals.

**Status:** Proof via reduction to [OpenAI's effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271). Not formalized in Lean.

**Alexey Kravatskiy** · Version 1.0 · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
