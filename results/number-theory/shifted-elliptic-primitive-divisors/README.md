# Primitive prime ideals in shifted elliptic denominators

**Problem.** Let $P,Q$ be points of an elliptic curve over a number field, with $P$ of infinite order and $nP+Q\ne O$ for all $n\ge1$. [Everest and Shparlinski (2005), p. 115](https://doi.org/10.1017/S0017089504002113) expected each sufficiently late denominator of $x(nP+Q)$ to have a prime ideal absent from all earlier positive terms.

**Answer.** Yes. The new prime can be taken outside any prescribed finite set and with exponent two in the $x$-coordinate denominator. The finite exceptional list is computable. For independent points such primes account for asymptotically all of the logarithmic norm.

**Scope.** This is the individual-term expectation, not the stronger prediction of arbitrarily many distinct new primes per term on p. 117. The note also classifies the obstruction when testing against smaller absolute values of signed indices, a different convention used by [Verzobio (2021)](https://doi.org/10.1007/s40993-021-00267-9). It treats prime ideals over the given field, not prime factors of norms.

**Status:** Proof via reduction to [OpenAI's effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271). Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)

[Corollary on arbitrary products and powers](PRODUCT-POWERS.md)
