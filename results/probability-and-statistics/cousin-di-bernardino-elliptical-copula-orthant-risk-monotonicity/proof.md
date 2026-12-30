# Orthant risk measures need not increase with the confidence level (2012)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

30 December 2026

## Abstract

A smooth positive bivariate loss vector having a Gaussian copula of correlation −1/2 simultaneously refutes the confidence-level monotonicity of the lower- and upper-orthant VaR and CTE vectors. It has finite moments of all positive orders.

## Original question

Areski Cousin and Elena Di Bernardino, *A multivariate extension of Value-at-Risk and Conditional-Tail-Expectation*, [arXiv:1111.1349v2, 11 October 2012, p. 30](https://arxiv.org/pdf/1111.1349v2#page=30), ask about componentwise confidence-level monotonicity for elliptical dependence, reporting numerical evidence for Gaussian copulas. The [4 April 2013 revision, p. 22](https://arxiv.org/pdf/1111.1349v3#page=22) repeats the question for lower- and upper-orthant VaR; the published paper is *On multivariate extensions of Value-at-Risk*, Journal of Multivariate Analysis 119 (2013), 32–46, [DOI](https://doi.org/10.1016/j.jmva.2013.03.016), p. 45. The two CTEs are set out in [On multivariate extensions of Conditional-Tail-Expectation](https://doi.org/10.1016/j.insmatheco.2014.01.013) (2014), with exact definitions in the [author's 2014 presentation, slides 18–19](https://www.acousin.net/Docs/Cousin_IWAP_Antalya_June_2014.pdf#page=19). Cousin's [2015 habilitation, pp. 29–32](https://www.acousin.net/Docs/HDR.pdf#page=33) reviews all four measures and expressly asks about elliptical copulas. This is one linked question, not four unrelated new problems.

## Statement

Let $\Phi$ be the standard normal distribution function, and let $Z=(Z_1,Z_2)$ be a centered bivariate normal vector with standard normal marginals and correlation $\rho=-1/2$. Write $F_Z$ for its CDF. Define the positive constants
$
 p=\Phi(-6\sqrt2),\qquad c=\frac16-e^{-12/5},\qquad
 \eta=\frac{pc}{2e^{1/2}},
$
and increasing smooth functions
$
 f(z)=\Phi(z-12)+\eta e^z,\qquad
 g(z)=\Phi(z+12)+\eta e^z.
$
Let $X=(f(Z_1),g(Z_2))$. This vector has a strictly positive smooth density throughout $(0,\infty)^2$, finite moments of all positive orders, strictly increasing marginal CDFs, partially increasing joint CDF $F$ (strict in the interior), and Gaussian copula with $\rho=-1/2$.

Let $T=F(X)$, $S=\bar F(X)$, where the joint survival function is $\bar F(x)=P(X_1>x_1,X_2>x_2)$. The four risk vectors of interest are
$
 \underline{\mathrm{VaR}}_\alpha(X)=E[X\mid T=\alpha],\qquad
 \overline{\mathrm{VaR}}_\alpha(X)=E[X\mid S=1-\alpha],
$
$
 \underline{\mathrm{CTE}}_\alpha(X)=E[X\mid T\ge\alpha],\qquad
 \overline{\mathrm{CTE}}_\alpha(X)=E[X\mid S\le1-\alpha].
$
The lower-orthant VaR and CTE fail to be nondecreasing in their first component as $\alpha$ increases on $(0,1)$; the upper-orthant VaR and CTE fail to be nondecreasing in their second component. The VaR claim holds for every version of the level conditional expectation, including the original band's limiting definition wherever it exists. Thus even a Gaussian copula does not imply the monotonicity asked for.

## Proof

### 1. Gaussian orthant probability and PIT invariance

Let $Z'$ be an independent copy of $Z$, and $G$ an independent standard normal. Since $f,g$ are strictly increasing bijections from $\mathbb R$ to $(0,\infty)$, Kendall scores are invariant under these marginal maps:
$
 T=F_Z(Z)=P(Z'_1\le Z_1,Z'_2\le Z_2\mid Z),\qquad
 S=F_Z(-Z).
$
The second equality uses central symmetry and continuity of the bivariate Gaussian. Since $Z-Z'$ is centered bivariate normal with correlation $-1/2$, the Gaussian quadrant probability gives
$
 E T=E S=\frac14+\frac{\arcsin(-1/2)}{2\pi}=\frac16.
$
For completeness, write the standardized differences as $U$ and $-U/2+\sqrt3 V/2$ for independent standard normals $U,V$. The event that both are nonnegative consists of a planar angular sector of width $\pi/3$, hence has probability $(\pi/3)/(2\pi)=1/6$ by rotational invariance.

### 2. Strictly negative and positive covariances

Let $H(z)=\Phi(z-12)$, so $H(Z_1)=P(Z_1-G\ge12\mid Z)$. Put $A=Z_1-G$, $D=Z_2-Z'_2$. Both have variance 2 and $\mathrm{Cov}(A,D)=-1/2$; the pair is jointly centered Gaussian. Conditional on $A=a$,
$
 D\sim N(-a/4,15/8),
$
and $P(A\ge12)=p$. Consequently
$
 E[H(Z_1)T]
 =P(A\ge12,Z_1-Z'_1\ge0,D\ge0)
 \le P(A\ge12,D\ge0).
$
The equality follows since $G$ is independent of $Z'$ and $Z$, and the two events defining $H(Z_1)$ and $T$ are independent conditionally on $Z$. Given $A=a\ge12$, the mean of $D$ is at most $-3$, so the Gaussian exponential bound $P(N(0,1)\ge u)\le e^{-u^2/2}$ yields
$
 P(D\ge0\mid A=a)\le e^{-9/(2\cdot15/8)}=e^{-12/5}.
$
It follows from $EH(Z_1)=p$ and $ET=1/6$ that
$
 \mathrm{Cov}(H(Z_1),T)\le-pc<0.
$
Here $c>0$ since $e^{12/5}>1+12/5+(12/5)^2/2>6$.

For every random variable $R\in[0,1]$, both $E(e^{Z_i}R)$ and $Ee^{Z_i}ER$ lie in $[0,e^{1/2}]$, so $|\mathrm{Cov}(e^{Z_i},R)|\le e^{1/2}$. Our choice of $\eta$ therefore gives
$
 \mathrm{Cov}(X_1,T)\le-pc+\eta e^{1/2}=-pc/2<0. \tag{1}
$
By exchangeability and central symmetry of $Z$,
$
 \mathrm{Cov}(\Phi(Z_2+12),S)
 =-\mathrm{Cov}(H(-Z_2),F_Z(-Z))
 =-\mathrm{Cov}(H(Z_1),T)\ge pc.
$
Hence
$
 \mathrm{Cov}(X_2,S)\ge pc-\eta e^{1/2}=pc/2>0. \tag{2}
$
No numerical integration is required.

The maps $f,g$ have strictly positive derivatives (normal density plus $\eta e^z$), limits $0$ and $+\infty$, and smooth inverses by the inverse function theorem. Thus the positive density claim follows by coordinate transformation of the nonsingular Gaussian density. Each component is bounded above by $1+\eta e^{Z_i}$, ensuring all moments. The joint CDF is nondecreasing in each coordinate and strictly increasing in the interior, since each partial derivative is positive there. Survival decreases strictly in each coordinate in the interior. This verifies the actual regularity and positive support.

### 3. The lower and upper VaRs

For a bounded scalar score $R$ and integrable random variable $Y$, write $m(r)=E[Y\mid R=r]$ for a conditional-mean version. Then
$
 \mathrm{Cov}(Y,R)=\mathrm{Cov}(m(R),R)
 =\tfrac12 E[(m(R)-m(R'))(R-R')],
$
where $R'$ is an independent copy of $R$. This identity is just expansion using independence and is justified by integrability. A nondecreasing $m$ makes the covariance nonnegative; a nonincreasing $m$ makes it nonpositive. Equation (1) therefore refutes any nondecreasing first-coordinate lower VaR version, and (2) refutes any nondecreasing second-coordinate upper VaR version because the argument of the upper conditional mean is $1-\alpha$.

The original conditions on null probability level sets pose no obstacle. With $\varphi=\Phi'$, the Gaussian CDF satisfies
$
 \partial_y F_Z(z,y)
 =\varphi(y)\Phi((z-\rho y)/\sqrt{1-\rho^2})>0
$
for all finite $z,y$, and $y\mapsto F_Z(z,y)$ increases smoothly from zero to $\Phi(z)$. Therefore $(z,y)\mapsto(z,F_Z(z,y))$ is a smooth bijection to the open region $\{(z,t):0<t<\Phi(z)\}$, with positive Jacobian and smooth inverse. The law of $(Z_1,T)$ has a positive density there. Integrating shows $T$ has an absolutely continuous law, with density positive and finite almost everywhere on $(0,1)$. For the finiteness statement, any probability density is finite a.e. and every open subinterval here has positive probability; for positivity, for each fixed $t\in(0,1)$ the range $z>\Phi^{-1}(t)$ gives positive density. The same holds for $(Z_2,T)$ by exchangeability and for $S$ by central symmetry. Smooth transformation of the first coordinate also gives the analogous joint densities with the $X_i$.

Let $b(t)$ be the density of $T$, and $a_i(t)$ the integral of $x$ against the joint density of $(X_i,T)$ in the $x$ coordinate. Both $a_i,b$ are integrable and $b>0$ almost everywhere. The source's density formula and one-/two-sided shrinking-band definitions of $E[X_i\mid T=t]$ agree with $a_i(t)/b(t)$ at almost every $t$ by the Lebesgue differentiation theorem (and the same argument applies to $S$). Therefore any nondecreasing level-wise version would contradict the strict covariance sign. The result is not an artifact of selecting values on null-probability level sets or requiring pointwise existence at every level.

### 4. The lower and upper CTEs

For the lower first component suppose $L(a)=E[X_1\mid T\ge a]$ were nondecreasing for $0<a<1$. Since $0<T<1$ a.s. and $E|X_1|<\infty$, dominated convergence gives $L(a)\to EX_1$ as $a\downarrow0$. Thus $L(a)\ge EX_1$, and
$
 \mathrm{Cov}(X_1,T)
 =\int_0^1 E[(X_1-EX_1)1_{\{T\ge a\}}]\,da
 =\int_0^1 P(T\ge a)(L(a)-EX_1)\,da\ge0,
$
contradicting (1). Fubini applies since the score is bounded and the loss integrable. Each threshold event has positive probability by the density verified above.

For the upper second component $U(\alpha)=E[X_2\mid S\le1-\alpha]$, suppose it were nondecreasing in $\alpha$. Then $V(a)=E[X_2\mid S\le a]$ is nonincreasing in $a$. As $a\uparrow1$, $V(a)\to EX_2$, so $V(a)\ge EX_2$ for $0<a<1$. But
$
 \mathrm{Cov}(X_2,S)
 =-\int_0^1 E[(X_2-EX_2)1_{\{S\le a\}}]\,da
 =-\int_0^1 P(S\le a)(V(a)-EX_2)\,da\le0,
$
contradicting (2). The first equality follows from $\int_0^1 1_{\{S\le a\}}\,da=1-S$. This completes the four refutations.

## Related work

Cousin and Di Bernardino's 2012 Proposition 2.8 and Corollaries 2.3, 3.2, 3.3 and 2013 Proposition 2.9 and Corollary 2.5 give sufficient positive-dependence/Archimedean monotonicity conditions. Their 2013 preprint formulas (12)–(13) give quantile transformation of conditional means. Werner Hürlimann, *On some properties of two vector-valued VaR and CTE multivariate risk measures for Archimedean copulas*, ASTIN Bulletin 44(3) (2014), 613–633, [DOI](https://doi.org/10.1017/asb.2014.15), addresses the Archimedean setting. Andres Mauricio Molina Barreto, *On a Multivariate Extension for Copula-Based Conditional Value at Risk*, J. Stat. Theory Appl. 25 (2026), article 21, [DOI](https://doi.org/10.1007/s44199-026-00174-x), equation (21) and Propositions 3–4, studies weighted lower CTE components, including a single component as a special case; confidence monotonicity is asserted under Archimedean assumptions. Our Gaussian-copula example refutes the proposed universal elliptical extension. The ordinary copula invariance and Gaussian/covariance identities are standard. No characterization for arbitrary copulas, positive Gaussian correlations, or prescribed elliptical marginal distributions is claimed.

## AI Usage

OpenAI Dot developed the explicit Gaussian-copula counterexample, proved the covariance inequalities and the four nonmonotonicity conclusions, and prepared the exposition.

## AI Reviewers

Two separate OpenAI Dot research agents independently checked the original formulations, proof and relevant prior work; the second review was blinded to the first review's verdict.
