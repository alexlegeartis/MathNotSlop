# Classification of Student convolution mixtures (2008)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 31 December 2026; revised 1 January 2027.

**Abstract.** We classify the positive real convolution powers of Student laws that are mixtures of ordinary Student laws at the fixed scale prescribed by Berg and Vignat (2008). Apart from the original law and the Cauchy case, such a mixture exists exactly at positive integer convolution times for Student laws with odd degrees of freedom, where the mixtures were already known. Arbitrary mixing distributions over the degrees of freedom do not enlarge these cases. We prove that any such distribution is unique and must lie on a finite order grid.

For $\nu>0$ and an integer $d\ge1$, write
\[
 A_{\nu,d}=\frac{\Gamma(\nu+d/2)}{\pi^{d/2}\Gamma(\nu)},\qquad
 f_{\nu,d}(x)=A_{\nu,d}(1+\|x\|^2)^{-\nu-d/2},
 \quad x\in\mathbb R^d .
\]
This spherical Student density has $2\nu$ degrees of freedom. Its characteristic function is $k_\nu(\|u\|)$, where
\[
 k_\nu(t)=\frac{2^{1-\nu}}{\Gamma(\nu)}t^\nu K_\nu(t)\quad(t>0),
 \qquad k_\nu(0)=1.
\]
Here $K_\nu$ is the modified Bessel function of the second kind. The law is infinitely divisible; $f_{\nu,d}^{*c}$ for real $c>0$ is the density whose characteristic function is $k_\nu(\|u\|)^c$. In the normalization used here its inverse Fourier formula has the factor $(2\pi)^{-d}$.

Cufaro Petroni [9, Proposition 5.2 and §5.3, preprint pp. 18–20] gave finite mixture coefficients at integer times starting with three degrees of freedom, and proposed an extension allowing continuous mixing over orders. Berg and Vignat proved positivity and posed the fixed-scale extension below as Conjecture 3 [5, p. 3]:


\[
 f_{\nu_0,1}^{*c}(x)=\int_{[\nu_0,\infty)}c^{-1}f_{\nu,1}(x/c)\,Q(d\nu),
 \qquad \nu_0,c>0,
\]
for a probability distribution $Q$ over the orders.

[Berg and Vignat (2008), Conjecture 3, p. 3](https://arxiv.org/pdf/0803.3198v1#page=3); reformulated in probability-measure notation.

Theorems 1 and 2 give the odd-degree integer-time case and the exact density tail for all positive real times. Theorem 3 excludes noninteger times on the discrete odd-degree grid beyond the Cauchy case, not arbitrary mixing. The reformulation above corrects the printed integration differential.

**Theorem 1.** For every integer $d\ge1$ and all $\nu_0,c>0$, there exists a probability measure $Q$ on $(0,\infty)$ satisfying
\[
 f_{\nu_0,d}^{*c}(x)=\int_{(0,\infty)}c^{-d}f_{\nu,d}(x/c)\,Q(d\nu) \tag{1}
\]
for every $x\in\mathbb R^d$ if and only if at least one of the following holds:
- $c=1$;
- $\nu_0=1/2$;
- $\nu_0=m+1/2$ for an integer $m\ge1$, and $c$ is a positive integer.

Whenever (1) holds, $Q$ is unique and is supported on the finite grid
\[
 \{\nu_0,\nu_0+1,\ldots,M\},
 \qquad M=\frac12+c\left(\nu_0-\frac12\right).
\]
In particular $M-\nu_0$ is a nonnegative integer. Both endpoint masses are positive (or the sole mass is one when the grid is a singleton).



The fixed scale in (1) is $c$; we make no assertion about mixtures simultaneously randomizing scale and order, or about a different scale shared by the components.

**Proof.**
The characteristic function of each scaled component in (1) is $k_\nu(c\|u\|)$. Fubini applies on the product of the mixing probability space and Lebesgue space, since the nonnegative densities have mass one and the complex exponential has modulus one. Restricting frequencies to a coordinate ray gives, for $u>0$,
\[
 k_{\nu_0}(u)^c=\int_{(0,\infty)} k_\nu(cu)\,Q(d\nu). \tag{2}
\]
This scalar identity is valid in every dimension.

### The mixing probability has a finite order grid

The large-argument decay of $K_\nu$ recovers the atoms of the arbitrary mixing measure, without any discreteness or bounded-support assumption.

Set
\[
 W_\nu(t)=e^t t^{1/2-\nu}k_\nu(t),\qquad
 D_\nu=\frac{2^{1-\nu}\sqrt{\pi/2}}{\Gamma(\nu)} .
\]
The usual large-argument expansion of $K_\nu$ [8, Eq. 10.40.2] gives $W_\nu(t)\to D_\nu>0$ and a full Poincaré expansion in integer powers of $1/t$. We use this along $t=1,2,\ldots$, and under positive constant rescalings of that sequence. For clarity, if $F(t)$ has coefficients $a_j$, its residuals can be defined by
\[
 R_0=F,\qquad R_{j+1}(t)=t(R_j(t)-a_j),\qquad R_j(t)\longrightarrow a_j.
\]
Indeed $R_j(t)=t^j(F(t)-\sum_{i<j}a_i t^{-i})$; this is the usual equivalent characterization of a Poincaré expansion [8, Eq. 2.1.15]. Expansions can be subtracted and, at a positive leading limit, composed with a fixed real power [8, Section 2.1(iii)].

Write $t=cu$ in (2) and multiply by the factor $e^t t^{1/2-M}$. The identity becomes
\[
 c^{-c(\nu_0-1/2)}W_{\nu_0}(t/c)^c
   = \int_{(0,\infty)} W_\nu(t)t^{\nu-M}\,Q(d\nu). \tag{3}
\]
The left side has a full expansion with positive leading constant. For atom extraction we need a uniform bound.

For $0<\nu\le L$, $t\ge1$, the integral representation [8, Eq. 10.32.9] and the substitution $y=\sqrt t\,v$ give
\[
 e^t\sqrt{t}K_\nu(t)
 =\int_0^\infty e^{-t(\cosh(y/\sqrt t)-1)}
            \cosh(\nu y/\sqrt t)\,dy .
\]
The inequalities $\cosh a\ge1+a^2/2$ and $\cosh(\nu y/\sqrt t)\le e^{Ly}$ bound this integrand by $e^{-y^2/2+Ly}\le e^{L^2}e^{-y^2/4}$. The latter is integrable. Moreover $2^{1-\nu}/\Gamma(\nu)$ stays bounded on $0<\nu\le L$: the relation $\Gamma(\nu+1)=\nu\Gamma(\nu)$ gives a continuous extension of this factor to zero. Thus
\[
 0\le W_\nu(t)\le C_L\qquad (0<\nu\le L,\ t\ge1), \tag{4}
\]
where the constant is independent of $t$ and $\nu$.

For any $\nu>M$ the integrand in (3) tends to infinity, while its integral has a finite limit. For arbitrary $B>0$, truncate it by $B$ on $\{\nu>M\}$ and set it to zero elsewhere. Dominated convergence gives limit $B Q((M,\infty))$, bounded by the original integral's limit. Hence $Q((M,\infty))=0$. This argument applies at each subsequent subtraction. In particular $M>0$, since $Q$ is a probability on positive orders.

At a step $L=M-j>0$ for an integer $j\ge0$, suppose the residual measure $Q_L$ after removing preceding atoms is carried by $(0,L]$. Its normalized contribution is
\[
 H_L(t)=\int_{(0,L]} W_\nu(t)t^{\nu-L}\,Q_L(d\nu).
\]
Initially this is the right side of (3). Suppose $H_L$ has a full expansion with leading constant $a_L$. The integrand tends to zero for $\nu<L$, and to $D_L$ for $\nu=L$. By (4) and $t^{\nu-L}\le1$, dominated convergence yields
\[
 a_L=D_L\,Q_L(\{L\}).
\]
Since $D_L>0$, this determines $w_L=Q_L(\{L\})$, possibly zero. The top atom $L=M$ is charged since its leading constant is positive.

Remove this atom and pass to the next grid point. Exactly,
\[
 H_{L-1}(t)
 =t\big(H_L(t)-w_LW_L(t)\big)
 =\int W_\nu(t)t^{\nu-(L-1)}\,Q_{L-1}(d\nu),
 \qquad Q_{L-1}=Q_L|_{\{\nu\ne L\}}.
\]
This is a nonnegative residual contribution. Since $a_L=w_LD_L$, subtraction cancels the leading coefficient; multiplication by $t$ shifts the expansion to the next integer order. Therefore $H_{L-1}$ again has a finite leading limit and a full expansion. The truncated dominated-convergence argument from the first step now shows that $Q_{L-1}$ is supported on $\nu\le L-1$. This establishes the induction. Once $L\le0$, the remaining positive-order measure is zero.

Thus $Q$ is carried by the finitely many positive points of the descending grid $M,M-1,\ldots$. Two mixing measures satisfying (3) have the same first mass and residual contribution, and inductively all subsequent masses agree. Both residual measures are zero at the last step, so the measures coincide.

Let $\lambda$ be the smallest charged order, which exists by the finite support and mass one. Along a coordinate ray of length $r>0$,
\[
 c^{-d}f_{\nu,d}(r e_1/c)\sim
 c^{2\nu}A_{\nu,d}r^{-2\nu-d}.
\]
By the now finite support and positivity, the mixture has positive leading coefficient $Q(\{\lambda\})c^{2\lambda}A_{\lambda,d}$ at exponent $2\lambda+d$. Berg and Vignat's tail theorem [5, Theorem 2, p. 5] gives the positive leading term $c A_{\nu_0,d}r^{-2\nu_0-d}$ for the left side. Distinct powers cannot both give finite nonzero normalized limits, so $\lambda=\nu_0$. No tail limit has been exchanged with an unbounded mixing measure.

Thus $J=M-\nu_0$ is a nonnegative integer with both endpoints charged (mass one if $J=0$). The scalar identity becomes
\[
 k_{\nu_0}(u)^c=\sum_{j=0}^J p_j k_{\nu_0+j}(cu),
 \qquad p_j=Q(\{\nu_0+j\})\ge0,\quad\sum_{j=0}^J p_j=1 . \tag{5}
\]
### Analytic germs exclude non-half-integer and integer orders

Every summand in (5) has the same two kinds of local terms at zero, while a nontrivial real power of the generating function creates a third. We use only positive real arguments.

For a noninteger $\nu>0$, the power series for $I_{\pm\nu}$ and their connection with $K_\nu$ [8, Eqs. 10.25.2 and 10.27.4] yield
\[
 k_\nu(u)=A(u^2)+u^{2\nu}B(u^2), \qquad
 A(0)=1,\quad B(0)=2^{-2\nu}\Gamma(-\nu)/\Gamma(\nu)\ne0. \tag{6}
\]
Here $A$ and $B$ are analytic near zero. For positive integer $\nu=m$, the expansion [8, Eq. 10.31.1] gives instead
\[
 k_m(u)=A(u^2)+u^{2m}\log u\,B(u^2),\qquad
 A(0)=1,\quad B(0)=\frac{(-1)^{m+1}2^{1-2m}}{\Gamma(m)m!}\ne0. \tag{7}
\]
The constant involving $\log 2$ in (7) is absorbed into $A$.

If $\nu_0\notin\frac12\mathbb Z$, all the orders $\nu_0+j$ in (5) are nonintegers. Each scaled summand has the form (6) with common singular factor $u^{2\nu_0}$, since $u^{2j}$ and the scale $c$ can be absorbed into the analytic coefficients as a polynomial factor in $u^2$ and a changed analytic argument $c^2u^2$. If $\nu_0=m$ is a positive integer, all summands have form (7) with common singular factor $u^{2m}\log u$: the added factor $\log c$ from $\log(cu)$ multiplies an ordinary integer power of $u^2$ and hence contributes to the analytic term.

In either case put $s(u)=u^{2\nu_0}$, or $s(u)=u^{2m}\log u$ in the integer case. There are analytic functions $A,B,C,D$ near zero, with $A(0)=1$ and $B(0)\ne0$, such that (5) asserts
\[
 (A(u^2)+s(u)B(u^2))^c=C(u^2)+s(u)D(u^2). \tag{8}
\]
Let $Y(u)=s(u)B(u^2)/A(u^2)$. Near zero $A>0$ and $Y(u)\to0$ (also $u^\alpha\log u\to0$ for $\alpha>0$). Taylor expansion at zero gives
\[
 (1+y)^c=1+cy+y^2\psi(y),\qquad
 \psi(0)=c(c-1)/2 ,
\]
where $\psi$ is analytic near zero. Substituting $Y(u)$ in this equality and multiplying by $A(u^2)^c$ shows that the left side of (8) equals
\[
 A(u^2)^c+cA(u^2)^{c-1}s(u)B(u^2)+A(u^2)^cY(u)^2\psi(Y(u)).
\]
Since $A(0)=1$, the first two coefficient functions are analytic in $u^2$. Put
\[
 E(x)=C(x)-A(x)^c,\qquad
 F(x)=D(x)-cA(x)^{c-1}B(x).
\]
Then $E,F$ are analytic near zero and (8) implies
\[
 \frac{E(u^2)+s(u)F(u^2)}{s(u)^2}
 \longrightarrow B(0)^2\,\frac{c(c-1)}2
 \qquad(u\downarrow0). \tag{9}
\]
After cancellation the left side equals
$A(u^2)^c(B(u^2)/A(u^2))^2\psi(Y(u))$, since $s(u)\ne0$ for sufficiently small $u>0$.

The finite limit in (9) must be zero. Indeed an analytic function either vanishes near zero or has a lowest nonzero Taylor coefficient; in the latter case its value at $u^2$ is $u^{2j}e(u)$, with $j\ge0$ integral, $e$ continuous and $e(0)\ne0$.

First let $\nu_0\notin\frac12\mathbb Z$. Discard identically zero terms. The two possible leading exponents in the numerator of (9) are $2j$ and $2\nu_0+2\ell$. They are distinct, and neither equals $4\nu_0$, because $2\nu_0$ is not an integer. If the smaller present exponent is below $4\nu_0$, dividing instead by that smaller power produces a nonzero limit, whereas (9) and the additional vanishing positive power of $u$ would give zero. This contradicts finiteness of (9). Thus any present term has exponent above $4\nu_0$ and the quotient tends to zero.

Now let $\nu_0=m$ be a positive integer. The two possible leading terms are $u^{2j}e(u)$ and $u^{2m+2\ell}\log u\,g(u)$. Order them first by increasing exponent, with the logarithmic term preceding the other at an equal exponent. If their least present exponent is below $4m$, divide by its leading power, and by $\log u$ if it is the logarithmic term. This gives a nonzero limit by the elementary power/log comparisons. Yet (9) would give zero since an additional strictly positive power of $u$ dominates either $\log u$ or $(\log u)^2$. If both present exponents are at least $4m$, the quotient in (9) tends to zero: at the boundary exponent $4m$ neither a constant nor a single logarithm can survive division by $(\log u)^2$. This includes a possible tie of exponents as well as an identically zero coefficient function.

In either case the claimed zero limit and $B(0)\ne0$ force $c(c-1)=0$, so $c=1$ as $c>0$.

### Half-integer orders and existence

If $\nu_0=m+1/2$ with $m\ge1$ integer, the grid (5) consists entirely of half-integers of that same form. Berg and Vignat's Theorem 3 [5, p. 7] rules out noninteger times for this discrete grid when $m\ge1$. Here is a direct justification of the finite-grid specialization. Their equation (2) gives $k_{m+1/2}(u)=e^{-u}q_m(u)$, where $q_m$ is a polynomial of degree $m$ with $q_m(0)=1$. The Bessel differential equation [8, Eq. 10.25.1] gives
\[
 u q_m''-(2u+2m)q_m'+2m q_m=0.
\]
Every root of $q_m$ is nonzero and simple: at a nonzero root of multiplicity at least two the lowest-order term of $u q_m''$ could not be canceled. Equation (5) now says $q_m(u)^c=P(u)$ for $u>0$, for a nonzero polynomial $P$ (the exponential factors cancel). Differentiating gives the polynomial identity $q_mP'=c q_m'P$. Comparison of multiplicities at a simple root of $q_m$ forces the multiplicity in $P$ to equal $c$; thus $c$ is a positive integer. When $m=0$, $q_0=1$ and this argument does not apply. This is the earlier discrete obstruction; it is the arbitrary-measure reduction that makes it applicable.

The positive cases are classical. For $c=1$ the identity holds with $Q=\delta_{\nu_0}$. For $\nu_0=1/2$, the elementary formula for $K_{1/2}$ [8, Eq. 10.39.2] gives $k_{1/2}(u)=e^{-u}$, so
$k_{1/2}(u)^c=k_{1/2}(cu)$. Fourier inversion gives (1) with $Q=\delta_{1/2}$ in every dimension. Finally, when $\nu_0=m+1/2$, $m\ge1$, and $c=N$ is a positive integer, the equal-weight instance of Berg and Vignat's Theorem 1 [5, p. 4] says that the law of $N^{-1}\sum_{i=1}^{N}X_i$, for independent $X_i$ with law $f_{\nu_0,d}$, is a convex combination of Student densities of orders $m+1/2,\ldots,Nm+1/2$. Scaling back by $N$ gives exactly the desired mixture, with scale $c=N$. These finite nonnegative weights sum to one, so they define the required probability on the orders.

The necessary cases cover all positive $\nu_0,c$; every listed case exists, and uniqueness and the endpoint claims were proved in the finite-grid step. □

In particular, the exact Conjecture 3 of Berg–Vignat, whose mixing measure is required to lie on $[\nu_0,\infty)$, has the same classification: the theorem allowed all positive orders initially, and any mixture was proved to have minimum order $\nu_0$. For example $\nu_0=1,\ c=3/2$ is a counterexample to the universal assertion.

## Related work

Berg and Vignat [4, preprint p. 3] recall the small odd-degree mixtures of Fisher and Healy and note that Walker and Saw [12] computed coefficients and conjectured positivity. Girón and del Castillo [7] claimed positivity in related inverse-gamma formulas. Berg and Vignat proved positivity [4, Theorem 2.6] and noted incomplete justification for Cufaro Petroni's coefficients [5, p. 5]. Atia and Zeng [2], Benabdallah and Atia [3], and Atia [1] refined the linearization coefficients and their recurrences. Our argument recovers the finite grid from arbitrary positive mixing and treats the non-half-integer order obstruction.

For comparison, in inverse-gamma terminology the fixed scale is $c^2b$, since an inverse gamma of shape $\nu$ and scale $b$ has Laplace transform $k_\nu(2\sqrt{bs})$. The positive expansion of Berg and Vignat [6, Eq. (2) and Theorem 3] for the sum of two arbitrary Student vectors uses a different family containing a factor $\|x\|^{2n}$. In dimension one, their Remark 2 also discusses Ruben's [11] fixed-order mixture with varying scales. Neither is the common-scale order mixture in (1). Podgórski and Wallin [10] address convolution-invariant subclasses of generalized inverse Gaussian mixing distributions and generalized hyperbolic laws, not arbitrary mixing of ordinary Student orders at a common scale. This classification does not exclude other families, variable scaling or approximation methods.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/981c081b29c23a7d77a6ecead47ac63bfb3cfce7/results/probability-and-statistics/petroni-berg-vignat-student-convolution-mixtures/lean) covers the theorem and literal one-dimensional restriction with actual Euclidean Student densities, inverse characteristic functions and probability measures. It proves Fubini, uniform Bessel bounds, finite-grid recovery, uniqueness, endpoint masses, both real analytic germ obstructions and all positive cases.

Seven established inputs remain explicit: the large-argument expansion and power operations on Poincaré expansions [8, Eq. 10.40.2 and §2.1(iii)]; individual Student Fourier identities and Fourier inversion [5, Eq. (1) and proof of Theorem 1]; the density tail [5, Theorem 2]; the individual small-argument analytic germs [8, Eqs. 10.25.2, 10.27.4 and 10.31.1]; the earlier discrete obstruction and positive half-integer mixtures [5, Theorems 3 and 1]. Neither finite support nor the arbitrary-mixture classification is assumed. The inverse-gamma analogy is contextual, not a separate formalized theorem.

Carles Marín's [Gaussian–Gamma mixture formalization](https://github.com/karlesmarin/formalizations/blob/10fb1d98dafe046acb36995e493a19c7694a410e/Formalizations/Probability/Distributions/Superstatistics/StudentMixture.lean#L60) verifies the different representation of a univariate Student density as a Gaussian precision mixture; it is not the present convolution classification, and it is not imported. Eighteen modules were independently replayed; twenty-four axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the finite-order recovery and original counterexample argument, the revised real analytic proof and its formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying eighteen modules. This is not human peer review.

## Revision history

This revision replaces the complex continuation argument with a real analytic Taylor and lowest-term comparison, makes the measure recovery and uniqueness steps explicit, clarifies the earlier discrete results and adds verification. The classification is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/49a1ee6dbcf77770f98f25fa7e810cb82977f5f4/results/probability-and-statistics/petroni-berg-vignat-student-convolution-mixtures/note.pdf).

## References

[1] Mohamed Jalel Atia. On the inverse of the linearization coefficients of Bessel polynomials. *Symmetry*, 16(6):737, 2024. [DOI](https://doi.org/10.3390/sym16060737)

[2] Mohamed Jalel Atia and Jiang Zeng. An explicit formula for the linearization coefficients of Bessel polynomials. *The Ramanujan Journal*, 28:211–221, 2012. [DOI](https://doi.org/10.1007/s11139-011-9348-4) · [arXiv:1109.4660v1](https://arxiv.org/abs/1109.4660v1)

[3] M. Benabdallah and M. J. Atia. Positivity and recursion formula of the linearization coefficients of Bessel polynomials. *Asian-European Journal of Mathematics*, 11(6):1850080, 2018. [DOI](https://doi.org/10.1142/S1793557118500808)

[4] Christian Berg and Christophe Vignat. Linearization coefficients of Bessel polynomials and properties of Student $t$-distributions. *Constructive Approximation*, 27(1):15–32, 2008. [DOI](https://doi.org/10.1007/s00365-006-0643-6) · [arXiv:math/0506458v1](https://arxiv.org/abs/math/0506458v1)

[5] Christian Berg and Christophe Vignat. On some results of Cufaro Petroni about Student $t$-processes. *Journal of Physics A: Mathematical and Theoretical*, 41(26):265004, 2008. [DOI](https://doi.org/10.1088/1751-8113/41/26/265004) · [arXiv:0803.3198v1](https://arxiv.org/abs/0803.3198v1)

[6] Christian Berg and Christophe Vignat. On the density of the sum of two independent Student $t$-random vectors. *Statistics & Probability Letters*, 80(13–14):1043–1055, 2010. [DOI](https://doi.org/10.1016/j.spl.2010.02.019) · [arXiv:0906.3037v1](https://arxiv.org/abs/0906.3037v1)

[7] F. Javier Girón and C. del Castillo. [A note on the convolution of inverted-gamma distributions with applications to the Behrens–Fisher distribution](https://rac.es/ficheros/doc/00043.pdf). *RACSAM*, 95(1):39–44, 2001.

[8] National Institute of Standards and Technology. [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/). Chapters 2 and 10.

[9] Nicola Cufaro Petroni. Mixtures in nonstable Lévy processes. *Journal of Physics A: Mathematical and Theoretical*, 40(10):2227–2250, 2007. [DOI](https://doi.org/10.1088/1751-8113/40/10/001) · [arXiv:math/0702058v1](https://arxiv.org/abs/math/0702058v1)

[10] Krzysztof Podgórski and Jonas Wallin. Convolution-invariant subclasses of generalized hyperbolic distributions. *Communications in Statistics – Theory and Methods*, 45(1):98–103, 2016. [DOI](https://doi.org/10.1080/03610926.2013.821489)

[11] Harold Ruben. On the distribution of the weighted difference of two independent Student variables. *Journal of the Royal Statistical Society: Series B*, 22(1):188–194, 1960. [DOI](https://doi.org/10.1111/j.2517-6161.1960.tb00365.x)

[12] Glenn A. Walker and John G. Saw. The distribution of linear combinations of $t$-variables. *Journal of the American Statistical Association*, 73(364):876–878, 1978. [DOI](https://doi.org/10.1080/01621459.1978.10480117)
