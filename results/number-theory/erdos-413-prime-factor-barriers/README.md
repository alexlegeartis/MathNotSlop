# How Rare Are Erdős's Prime-Factor Barriers?

**Result:** An unconditional upper bound of $x\exp[-(\varepsilon/4+o(1))(\log\log x)^2]$ for the number of $\varepsilon$-barriers up to $x$, for either $\omega$ or $\Omega$.

**Scope:** The exponent is exact for the stated small-prime relaxation. The existence of infinitely many barriers at $\varepsilon=1$ is not resolved.

**Proof date:** 8 December 2026.

- [Proof](solution.md)
- [Article](note.pdf) ([LaTeX source](note.tex))
- [Exact finite CRT and Bonferroni check](check.cjs)

## Lean replay

[The Lean replay](lean/README.md) checks the upper-rate bound for both $\omega$ and $\Omega$ and the exact rate for the small-prime relaxation. The only external input is the classical prime-harmonic estimate in Mertens's theorem. The replay does not settle infinitude for unit weight.
