# Failure of the total-exponent Pick conjecture for generalized polylogarithms (2013)

Alexey Kravatskiy · 28 December 2026

## Original question

Anbu Swaminathan's Conjecture 1 in Christian Berg, *Open problems*, Integral Transforms and Special Functions 26(2) (2015), 90–95, pp. 91–92 ([10.1080/10652469.2014.973193](https://doi.org/10.1080/10652469.2014.973193)), presented 29 March 2013 and published online 7 November 2014, concerns the normalized series

$$
\Phi_{p,q}(a,b;z)=\sum_{k\ge1}\frac{(1+a)^p(1+b)^q}{(k+a)^p(k+b)^q}z^k.
$$

For parameters with real parts of the exponents positive and denominators nonzero, the conjecture asks whether ordering the total exponents, $0\le p_1+q_1\le p_2+q_2$, makes the quotient $R=\Phi_{p_1,q_1}(a,b;z)/\Phi_{p_2,q_2}(a,b;z)$ a Pick function. A Pick function is holomorphic in the upper half-plane with nonnegative imaginary part. The counterexample below uses positive real integer parameters, so no branch or denominator ambiguity arises.

## Refutation

For real $a,b>-1$, set $A=(1+a)/(2+a)$ and $B=(1+b)/(2+b)$. For positive real exponents the first terms of the series are $z+A^pB^qz^2+O(z^3)$. The quotient extends analytically to zero and satisfies

$$
R(z)=1+(A^{p_1}B^{q_1}-A^{p_2}B^{q_2})z+O(z^2).
$$

A negative coefficient of $z$ implies $\operatorname{Im}R(iy)<0$ for all sufficiently small $y>0$.

Choose $a=1,b=3$, numerator exponents $(3,1)$ and denominator exponents $(1,4)$. Their sums satisfy $4<5$, while

$$
R'(0)=\frac{32}{135}-\frac{512}{1875}=-\frac{608}{16875}<0.
$$

This disproves the full literal conjecture even with strict total-exponent ordering.

## A boundary for fixed real shifts

If $a<b$ then $0<A<B<1$. The exponent pairs $(2,1)$ and $(1,2)$ have equal totals, but $A^2B<AB^2$, so their quotient has negative derivative at zero. Increasing the denominator's second exponent by a sufficiently small positive number preserves that strict coefficient inequality and makes the total ordering strict. If $a>b$, interchange shifts and corresponding exponents. Every unequal fixed real pair greater than $-1$ therefore fails the universal property.

For equal shifts $a=b=d>-1$ and $s=p+q>0$, the normalized series divided by $z$ is

$$
G_s(z)=\int_0^1\frac{h_s(t)}{1-tz}\,dt,
\qquad h_s(t)=\frac{(1+d)^s}{\Gamma(s)}t^d(-\log t)^{s-1}.
$$

Its $j$th moment is $(1+d)^s/(1+d+j)^s$ by the substitution $u=-\log t$. Its mass is one and it is a Hausdorff moment generating function, holomorphic on the slit plane. For $s_1\le s_2$ the density ratio is a positive constant times $(-\log t)^{s_1-s_2}$, which is nondecreasing. The quotient theorem of Ruscheweyh, Salinas and Sugawa (2009), Theorem 1.10, also stated by Roth, Ruscheweyh and Salinas (2008), Lemma 2.2, implies that $G_{s_1}/G_{s_2}$ is itself a Hausdorff moment generating function, hence Pick.

Thus total-exponent ordering guarantees a Pick quotient for every positive real exponent pair at fixed real shifts greater than $-1$ if and only if the shifts are equal. The positive implication is a direct specialization of an earlier theorem, not a separate new result.

## References and scope

- C. Berg, [Open problems](https://doi.org/10.1080/10652469.2014.973193), Integral Transforms and Special Functions 26(2) (2015), 90–95, Conjecture 1, pp. 91–92. Source text checked in pagination-preserving journal extraction; publisher PDF unavailable.
- S. Ruscheweyh, L. Salinas and T. Sugawa, *Completely monotone sequences and universally prestarlike functions*, Israel Journal of Mathematics 171 (2009), 285–304, [10.1007/s11856-009-0050-9](https://doi.org/10.1007/s11856-009-0050-9), Theorem 1.10.
- O. Roth, S. Ruscheweyh and L. Salinas, *A note on generating functions for Hausdorff moment sequences*, Proc. AMS 136 (2008), 3171–3176, [arXiv:0802.2475](https://arxiv.org/abs/0802.2475), Lemma 2.2.
- A. Swaminathan, [Geometric properties of ratios of hypergeometric functions](https://wmii.uwm.edu.pl/congressiomath/2022/pliki/abstracts_2022.pdf#page=44), Congressio Mathematica 2022 abstract book, p. 49; mentions related ratios without a precise conclusion.
- D. Mishra and A. Swaminathan, *Integral representation and functional inequalities involving generalized polylogarithm*, Mathematical Inequalities & Applications 29 (2026), 219–241, [10.7153/mia-2026-29-13](https://doi.org/10.7153/mia-2026-29-13); concerns individual functions.

The unpublished Swaminathan–Tsygvintsev preprint cited in the original source was unavailable for direct comparison. No exact earlier unequal-shift refutation was located in the literature examined; this is not an exhaustive priority determination. Adjacent open problems and classifications of individual exponent pairs are not claimed.

## AI Usage

OpenAI Dot developed the argument and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent independently checked the proof, source statement and related literature. No human or Lean verification is claimed.
