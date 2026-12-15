# The discrepancy of divisor logarithms modulo one

**Problem.** [Hall (1990), question following (3)](https://doi.org/10.1017/S0305004100069310), and [Tenenbaum (1996), conjecture following (2.19)](https://tenenb.perso.math.cnrs.fr/PPP/Udd%2BBehrend.pdf#page=13): for almost all integers $n$, is the unnormalized discrepancy of the fractional parts of $\log d$, over the divisors $d$ of $n$, smaller than every fixed positive power of $\tau(n)$?

**Answer.** No. For almost all positive integers in natural density,

$$
\log\Delta(n;\log)=\omega(n)\log(4/\pi)+O(\log\log\log n),
$$

where $\omega(n)$ counts distinct prime factors. Thus the exponent $\log(4/\pi)$ of $\log n$ in the Hall–Kátai upper bound cannot be removed.

**Scope.** Tenenbaum's logarithmic-density exponent at $\alpha=1$ is $\ell(1)=\log(4/\pi)/\log 2$, not zero. This matches [his upper bound, Corollary 11](https://tenenb.perso.math.cnrs.fr/PPP/Udd%2BBehrend.pdf#page=30). The argument does not determine $\ell(\alpha)$ at other values of $\alpha$.

**Status:** Unconditional refutation. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
