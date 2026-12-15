# Rigidity and Reduced Palm Laws for Band-Limited Determinantal Processes (2015 Question)

**Question.** [Ghosh and Krishnapur (2015), §2](https://arxiv.org/pdf/1510.08814v1#page=8) ask about the rigidity properties of stationary determinantal processes. We determine the possible conditional supports when the Fourier multiplier has compact support. We do not classify which multipliers yield rigidity.

**Result.** Let $0\le f\le1$ be a nonzero compactly supported Fourier multiplier on $\mathbb R^d$. For the associated stationary determinantal process exactly one of two alternatives holds:

1. The exterior determines the number of points inside any bounded region. Given that count, the conditional distribution of their positions is equivalent to independent uniform sampling.
2. The conditional distribution in each bounded region is equivalent to the local Poisson law.

Here equivalence means mutual absolute continuity. The theorem applies to Lebesgue space, not the integer lattice. The canonical reduced Palm measures at every tuple of distinct points are equivalent at equal orders, and at different orders exactly in the second alternative.

**Proof.** A complex test vector appended to the observed region gives an exact mean bound for the conditional analytic kernels. Each supported count therefore has positive density for almost every list of positions. Nesting observation windows constrains the two endpoints of the conditional count support; ergodicity forces either a singleton or every nonnegative integer.

**Consequence.** In the nonrigid projection case the sampled exponentials remain complete under arbitrary finite deletions, by [Bufetov, Qiu and Shamov, Theorem 1.4](https://ems.press/journals/jems/articles/17429).

[Proof (PDF)](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex)

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026
