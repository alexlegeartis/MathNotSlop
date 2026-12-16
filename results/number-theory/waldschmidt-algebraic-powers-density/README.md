# The sharp density exponent for products of algebraic powers (1997)

Written by Alexey Kravatskiy.

Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

[Proof (PDF)](note.pdf) · [LaTeX source](note.tex)

Waldschmidt’s [1997 question, p. 142, equation (1.7)](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/AA/ActaArith79_1997.pdf#page=6) asks how well products of bounded powers of algebraic numbers approximate real and complex targets. For every dense subgroup the exact compact covering exponent is the minimum excess rank per dimension over linear quotients of its logarithm group. Under Waldschmidt’s multiplicative-independence hypothesis, it is $(\ell-r_1-r_2)/(r_1+2r_2)$ for $\ell$ generators in $r_1$ positive real and $r_2$ complex coordinates. The same upper exponent holds globally for relative error. The literal uniform absolute-error statements on the unbounded target range fail; the paper gives a counterexample, and a separate counterexample to the rank-independent rate in [Waldschmidt’s Conjecture 4.21 (2004)](https://doi.org/10.17323/1609-4514-2004-4-1-245-305).

**Verification.** The covering proof uses the cited curve-period Subspace Theorem; the evaluation under the independence hypothesis also uses the logarithm corollary of the cited Schanuel preprint. The absolute-error obstructions are elementary. The application itself is not formalized in Lean.
