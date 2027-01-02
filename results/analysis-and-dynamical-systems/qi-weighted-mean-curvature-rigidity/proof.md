# Counterexamples and rigidity for weighted mean curvature (1999)

Note 1252. Alexey Kravatskiy. First published 24 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

## Abstract

We disprove both open problems of Qi (1999) concerning third logarithmic derivatives of monotone functions and separate logarithmic curvature of weighted means. The counterexamples are positive analytic functions and violate both the positive- and negative-parameter signs. We also prove that both curvature signs on every subinterval hold exactly when the logarithm of the integrand is affine in cumulative weight. On unweighted intervals with a continuous logarithm of the integrand that is twice continuously differentiable in the interior, the positive-parameter sign alone is equivalent to concavity, and the negative-parameter sign to convexity.

The two questions in Qi's 1999 report [2], p. 8, (3.4)–(3.6), repeated in the 2002 article [3], p. 1795, (49)–(51), concern (i) the signs of $F^2F'''-3FF'F''+2(F')^3$ for absolutely or completely monotone functions (we use strictly positive examples), and (ii) the separate logarithmic curvature in the two parameters of weighted means for a continuous nonnegative weight $p$, a continuous strictly positive integrand $f$, and either $f\ge1$ or $f<1$. The proposed signs are nonpositive at positive parameters and nonnegative at negative parameters (the common endpoint zero is also included in the source). We refute both signs at nonzero parameters. For the weighted means it suffices to restrict to the domains $(0,\infty)^2$ and $(-\infty,0)^2$, where both parameters have the same sign. Both open problems are false.

For a nonzero finite positive measure $\mu$ and bounded measurable $z$, set $G(t)=\int e^{tz}\,d\mu$, $K=\log G$, and $m_j=\int z^j e^{tz}\,d\mu/G(t)$. Differentiation under the integral gives $K'=m_1$, $K''=m_2-m_1^2$, $K'''=m_3-3m_1m_2+2m_1^3$, and $K^{(4)}=m_4-4m_1m_3-3m_2^2+12m_1^2m_2-6m_1^4$. These identities hold at each real t, including zero; boundedness gives the full exponential-integrability domain. With $z=\log f$ and $\mu$ the weighted interval measure, the logarithm of the mean is
$$
 L(r,s)=\int_0^1 K'((1-v)r+vs)\,dv.
$$
For a physical interval $[x,y]$ of positive mass, use $\mu=p(u)\,du$ restricted to the interval. The averaging identity here is the weighted analogue of Qi’s equations (1.9) and (2.6), and his Lemma (2.1) cites the earlier result of Qi, Xu and Debnath [4, Lemma 2.1], which already gives separate convexity of arithmetic integral averages. The weighted mean is $\exp L(r,s)$, with the original formula
$$
 M_{p,f}(r,s;x,y)=\left(\frac{\int_x^y p(u) f(u)^s\,du}{\int_x^y p(u) f(u)^r\,du}\right)^{1/(s-r)}
$$
when $r\ne s$, by FTC. At equal parameters $L(r,r)=K'(r)$, which gives its continuous diagonal definition. In particular the second derivative in s at $r=s=t$ is $K'''(t)/3$. Consequently separate curvature forces the stated third-cumulant sign, and conversely that sign on either open half-line gives joint curvature on the corresponding same-sign parameter quadrant by integrating the pointwise convexity or concavity of $K'$ composed with the affine parameter map. Continuity extends either sign to zero.



## Counterexamples to the two questions

**First counterexample.** Let $F_c(t)=(e^{ct}+6e^{2ct}+e^{3ct})/2$, $c=\pm1$. Its $n$th derivative is the same sum with factors $c^n,(2c)^n,(3c)^n$, so $c=1$ gives absolute monotonicity and $c=-1$ complete monotonicity. Exact substitution at $t=\pm\log2$ into $F_c^2F_c'''-3F_cF_c'F_c''+2(F_c')^3$ gives strictly positive at $+\log2$ and strictly negative at $-\log2$ for either c. For $c=1$ these are $156$ and $-39/1024$, respectively; for $c=-1$ they are $39/1024$ and $-156$. They violate both sign requirements.

**Second counterexample.** Take $p=1$ on $[-1,1]$ and $f=\exp(c+u^3)$, $c=2$ or $-2$. They satisfy $f\ge1$ and $f<1$, respectively. For uniform $U$ on $[-1,1]$ the odd moments of $U^3$ vanish; its moments of order 2,4 are $1/7,1/13$. Thus the third cumulant at zero is zero and its derivative is $1/13-3/49=10/637>0$. The third cumulant has the wrong sign on small positive and negative parameters. Translation by $c$ adds $ct$ to $K$ and preserves its third derivative, so the two examples refute both requirements for both classes of f.

## Exact two-sided interval rigidity

**Theorem 1.** Let $p\ge0$ be integrable on $[a,b]$ with positive total mass and let $z=\log f$ be bounded and measurable. Separate log-concavity on $(0,\infty)^2$ and separate log-convexity on $(-\infty,0)^2$ hold on every positive-mass subinterval if and only if
$$
 z(u)=A+B\int_a^u p(v)\,dv\qquad p(u)\,du\text{-a.e.}
$$
In this case both signs hold jointly as well.

**Proof.** A bounded Lebesgue measurable $z$ can be replaced by a bounded Borel representative equal to it Lebesgue-almost everywhere. Since $p(u)\,du$ is absolutely continuous with respect to Lebesgue measure, this replacement changes none of the weighted interval integrals or the weighted almost-everywhere conclusion. We work with this representative.

Write $P(u)=\int_0^u p$ after extending p by zero off [a,b]. Extend z arbitrarily boundedly and measurably there. For x<y let $M,U,V,W=\int_x^y p(1,z,z^2,z^3)$, respectively. A positive-mass interval has normalized moments U/M,V/M,W/M. The two separate signs and their continuous limit at t=0 force
$$
 C=M^2W-3MUV+2U^3=0.
$$
Take all endpoints simultaneously in the conull set where the four primitives (indeed all powers) have their a.e. derivative, and take p positive at both endpoints. M>0 then follows already from the derivative of P at the left endpoint: P is nondecreasing and has positive derivative at x, so P(y)>P(x). All these conditions concern ordinary real endpoints, not differentiation of z.

Define $A_r=Mr-U$, $S=MV-U^2$, and $E_r=A_r(A_r^2-3S)$. When varying an endpoint with derivative of the mass c and endpoint value r, the derivatives of U,V,W are $cr,cr^2,cr^3$. Direct differentiation gives $M C' = c(E_r+2C)$. Since C vanishes in a neighborhood of each endpoint by positive mass and continuity, at good x and y we get $E_{z(x)}=E_{z(y)}=0$. Hold x fixed; its endpoint identity holds throughout the open range of admissible y. Differentiate it in y, with q=z(y), r=z(x), obtaining
$$
 M E'_r=3p(y)[E_r-(A_r+A_q)(A_rA_q-S)].
$$
Thus $(A_r+A_q)(A_rA_q-S)=0$. Along with the two endpoint cubics this implies $A_r+A_q=0$: if the sum is nonzero then $A_rA_q=S$, and either one is zero (forcing S=0 and hence both zero) or their squares are both 3S. Squaring the product gives $S^2=9S^2$, hence S=0 and again both zero. No division by the variance or zero-variance exception is needed. It follows that
$$
 2\int_x^y pz=(P(y)-P(x))(z(x)+z(y)).
$$
For three ordered good endpoints, add the two consecutive identities and compare to the large one. The resulting identity is
$$
 (P(y)-P(x))(z(w)-z(y))=(P(w)-P(y))(z(y)-z(x)).
$$
Since P is strictly increasing on the set of good positive-weight points, any two such points determine a line, and every other point lies on that line by the same identity in the appropriate order. If the set has at most one point use a constant. Thus $z(u)=c+mP(u)$ at every good positive-weight interior point, hence $p(u)du$-a.e. on [a,b]. Absorb the value P(a) into c to obtain the cumulative-weight formula of the original statement.

Conversely, an affine function of P on [x,y] has the same weighted law as $A+Bv$ under Lebesgue measure on $(P(x),P(y)]$. Indeed, P is continuous and nondecreasing; for any t the measure of $\{u\in(x,y]:P(u)\le t\}$ is $(\min(t,P(y))-P(x))_+$. To see this if $t\ge P(x)$, choose the greatest point of the closed sublevel set in [x,y] and use IVT and monotonicity; below P(x) the set is empty. This also handles flat parts exactly. The weighted a.e. identity restricts to every subinterval. If B=0 the skewness is zero. Otherwise the MGF of $A+Bv$ on this mass interval is $1/|B|$ times $g(t)=(b_0^t-a_0^t)/t$, extended by $\log b_0-\log a_0$ at zero, with $a_0<b_0$ the exponentials of the two affine endpoint values. Qi [2], Corollary 3, (2.31), states the required two third-logarithmic-derivative signs for g. A positive scalar multiple has identical third log derivative. This gives both joint signs and hence both separate signs. This converse is therefore an application of an established special case; it is not credited as a new uniform-law inequality. $\square$

## One-sided smooth repair

**Theorem 2.** On a closed unweighted interval (in the mass coordinate), let $z$ be continuous and twice continuously differentiable in its interior. Separate log-concavity for the parameter domain $(0,\infty)^2$ on every nondegenerate subinterval holds if and only if z is concave. Separate log-convexity for the parameter domain $(-\infty,0)^2$ holds if and only if z is convex.

**Proof.** Concavity of $z$ implies the positive-parameter sign on every subinterval. Set $Y=\max z-z$ on the unweighted mass subinterval, so $Y\ge0$ and convex. For $s,t\ge0$ each nonempty sublevel set is a closed interval and convexity gives $\lambda\{Y\le s\}+(1-\lambda)\{Y\le t\}\subseteq\{Y\le\lambda s+(1-\lambda)t\}$. Taking lengths gives a concave CDF on the nonnegative half-line, permitting a zero atom. Tilting by $e^{-hY}$, $h\ge0$, preserves CDF concavity: on two consecutive value intervals (a,b], (b,c], the tilted average slopes are bounded below and above, respectively, by the original slopes multiplied by the same positive factor $e^{-hb}/\mathbb E[e^{-hY}]$. Thus the secant-slope test for concavity applies. By the classical Khintchine representation (Ion–Klaassen–van den Heuvel [1], §4 and Lemma A.1), this tilted distribution is $VR$, $V$ independent of $R$ and uniform on $[0,1]$, with $R\ge0$. Boundedness of $Y$ gives bounded $R$: if $Y\le M$ almost surely and $R>M+\varepsilon$ has positive probability, independence and $V>M/(M+\varepsilon)$ yield a contradiction. Its moments are $\mathbb E R^k/(k+1)$, so
$$
 \kappa_3(VR)=\tfrac14\mathbb E[R(R-\mathbb ER)^2]\ge0 .
$$
Translation and reflection give nonpositive skewness for the tilted z, and therefore even joint log-concavity. The negative-parameter result follows by reflecting z.

For necessity, if a $C^2$ function $z$ fails concavity, there exists a point with $z''>0$; on a smaller interval the derivative is strictly increasing. Choose the right part of that interval if the derivative at the point is nonnegative, the left part otherwise. Thus z is strictly convex and monotone on a nondegenerate interval. Translate its minimum to zero, obtaining Y, with a zero endpoint and a concave CDF. By the mixture formula its skewness at zero is nonnegative, and if it were zero, R would be supported on {0,E R}. In particular $R\le\mathbb E R=2\mathbb E Y$ almost surely, hence $Y\le2\mathbb EY$ almost surely. By continuity this bound holds at both endpoints. On the other hand, strict convexity gives 2E Y < Y(x)+Y(y), by integrating the strict chord inequality. Since one endpoint equals zero, the other exceeds 2E Y, a contradiction. So the third cumulant of z on this interval is strictly positive at t=0. Continuity contradicts the required nonpositive skewness at positive t. Reflection gives the corresponding necessity for convexity and negative parameters. $\square$

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/7a24031cafe72c47709418e8cc9e90b2c7ca39b1/results/analysis-and-dynamical-systems/qi-weighted-mean-curvature-rigidity/lean) verifies both original counterexamples without external theorem parameters, including both signs, the exact exponential evaluations, the literal weighted mean, and the diagonal derivative. It also verifies the necessity in the two-sided interval rigidity theorem without external theorem parameters and the full companion characterizations relative to two established results. The first is Qi [2], Corollary 3, (2.31), the third-logarithmic-derivative signs for the uniform generator; it is used in the affine converse. The second is the classical Khintchine scale-mixture representation, as stated by Ion–Klaassen–van den Heuvel [1], §4 and Lemma A.1; it is used in the one-sided smooth theorem. Neither input assumes the skewness inequality or the desired rigidity. The formal interval model uses a bounded Borel measurable $z$ and integrable nonnegative weight, with the sign condition on positive-mass subintervals. The Lebesgue-measurable extension above uses the usual almost-everywhere Borel representative and is not a separate formalized bridge. Both original counterexamples have grade A coverage; the full note has grade B coverage. All 32 accepted modules independently replayed, and all 38 audited declarations use standard Lean axioms.

## AI Usage

OpenAI Dot developed the explicit counterexamples, weighted endpoint rigidity argument, smooth one-sided characterization, and Lean formalization.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched argument, checked the original questions and established inputs, verified the exact formal scope and independently replayed every accepted Lean module. This is AI review.

## Revision history

The revision retains the conclusions but replaces the earlier quantile and differential-equation argument by direct endpoint polynomial identities, the earlier uniform-generator estimate by Qi’s established result, and the smooth Taylor argument by the strict chord and equality case of the scale-mixture formula. The original counterexamples are verified at exact parameters and the historical attribution of the integral-averaging argument is made explicit. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/qi-weighted-mean-curvature-rigidity/note.pdf) remains available.

## References

[1] Roxana A. Ion, Chris A. J. Klaassen, and Edwin R. van den Heuvel. Sharp inequalities of Bienaymé–Chebyshev and Gauß type for possibly asymmetric intervals around the mean. *TEST*, 32(2):566–601, 2023.
[doi:10.1007/s11749-022-00844-9](https://doi.org/10.1007/s11749-022-00844-9)  [arXiv:2208.08813v2](https://arxiv.org/abs/2208.08813v2)

[2] Feng Qi. [Logarithmic convexities of the extended mean values](https://rgmia.org/papers/v2n5/Conv-ext.pdf). *RGMIA Research Report Collection*, 2(5):643–652, Article 5, 1999.

[3] Feng Qi. Logarithmic convexity of extended mean values. *Proceedings of the American Mathematical Society*, 130(6):1787–1796, 2002.
[doi:10.1090/S0002-9939-01-06275-X](https://doi.org/10.1090/S0002-9939-01-06275-X)

[4] Feng Qi, Sen-Lin Xu, and Lokenath Debnath. A new proof of monotonicity for extended mean values. *International Journal of Mathematics and Mathematical Sciences*, 22(2):417–421, 1999.
[doi:10.1155/S0161171299224179](https://doi.org/10.1155/S0161171299224179)
