# Pasten's question on powerful values of primitive polynomials (2013)

**Problem.** [Pasten (2013), §1, last paragraph](https://people.math.harvard.edu/~hpasten/preprints/PowJNT.pdf#page=3) asks whether uniform bounds on powerful values extend from monic to nonmonic polynomials when their coefficients have no common factor.

**Answer.** Yes, for polynomials over the ring of integers of any number field whose coefficients generate the unit ideal. For degree $n$, there are computably finitely many primitive polynomials up to units with $\mu$-powerful values at any prescribed $(2\mu+1)(n-\mu+2)+1$ distinct inputs unless an irreducible factor has multiplicity at least $\mu$. This also gives a computable uniform bound for consecutive $\mu$-powerful values.

**Scope.** The proof uses [the effective bounded-degree truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L270). The fixed-input count is $5n+1$ for squareful values and $4n+3$ for $n$-powerful values. These are sufficient counts, not an optimality claim.

**Status:** Proof via reduction. Not formalized in Lean.

Posted by Alexey Kravatskiy · 16 December 2026

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the argument, checked the literature, and drafted the note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the local and global estimates and effectivity.
