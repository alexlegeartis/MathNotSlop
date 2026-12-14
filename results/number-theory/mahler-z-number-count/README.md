# A Power Saving in the Count of Mahler’s Z-Numbers

**Question.** [Mahler (1968)](https://doi.org/10.1017/S1446788700005371) asked whether there is a positive real $\xi$ with $\{\xi(3/2)^j\}<1/2$ for every integer $j\ge0$. Write $\mathcal Z$ for the set of these numbers.

**Result.** For some absolute $\delta>0$, every interval $I$ of length $X\ge2$ satisfies

$$
\#(\mathcal Z\cap I) \ll X^{\log_2(3/2)-\delta}.
$$

The same upper bound holds if the integer parts belong to any arithmetic progression of $X$ terms, uniformly in its first term and common difference.

**Scope.** Partial result. This saves a fixed, very small power of $X$ over [Flatto’s bound](https://doi.org/10.1090/conm/135/1185087). Whether even one $Z$-number exists remains open.

**Method.** The parity sequence of the integer parts is a word of the $3/2$-transformation. We bound the corresponding Fourier sum by pairing admissible blocks of equal length at selected positions. At several disjoint scales, a short string of phase differences determines the entire frequency. Hölder’s inequality combines these estimates.

**Proof date:** 14 December 2026 (UTC).

- [Proof](solution.md)
- [Article (PDF)](note.pdf)
- [LaTeX source](note.tex)
