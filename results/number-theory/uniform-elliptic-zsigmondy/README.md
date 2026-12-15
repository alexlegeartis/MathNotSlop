# A Uniform Elliptic Zsigmondy Theorem over the Rationals

**Alexey Kravatskiy · OpenSmallProblems · 15 December 2026**

[PDF](note.pdf) · [Proof](solution.md) · [LaTeX](note.tex)

**Question.** If $P$ has infinite order on an elliptic curve over $\mathbb Q$ in global minimal form and $x(nP)=A_n/B_n^2$ is reduced, is there a single bound on the last $n$ for which $B_n$ has no new prime divisor, independent of both the curve and the point? See [Everest–McLaren–Ward](https://arxiv.org/abs/math/0409540) and [Streng, Chapter V, p. 44](https://pub.math.leidenuniv.nl/~strengtc/mthesis.pdf#page=48).

**Result.** Yes, by reduction to [the truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L269). The logarithms of the new primes of good reduction $p>3$ occurring to exponent one sum to $(1+o(1))J_2(n)\widehat h_E(P)$ uniformly, where $J_2$ is the second Jordan totient. The cutoff is computable in principle, but we give no numerical value.

**Method.** Normalize the cubic so that it belongs to one of three pencils. The resulting divisor on a fixed surface bounds the radical of the denominator with an error linear in the height of the model. Möbius inversion isolates first occurrences.


**Prior result.** [Ingram, §7, Theorem 14 and Lemmas 15–16 (2009)](https://www.numdam.org/item/10.5802/jtnb.691.pdf#page=23) uses Vojta’s conjecture for quadratic points on one fixed curve to control all its minimal quadratic twists, counting denominator valuations with multiplicity. Here the $j$-invariant varies and primitive primes are required to occur to exponent one.

