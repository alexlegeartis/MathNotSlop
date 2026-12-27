::: slopquestion
Does the mean-direction stationary point, when it is a local maximum, give a unique global mode; and does the complementary threshold regime give precisely two modes, as conjectured after Proposition 1?
:::

Let $Z\sim N_d(\mu,V)$ with $V$ positive definite, $\mu\ne0$, $V\mu=\mu$, and $\det V=1$. The elliptically symmetric angular Gaussian (ESAG) distribution is the law of $Y=Z/\|Z\|$. Write $\alpha=\|\mu\|>0$, $e=\mu/\alpha$, and let $R$ be the largest eigenvalue of $V|_{e^\perp}$, with eigenspace $E_R$ of dimension $m$. Define $$I_k(\alpha)=\int_0^\infty r^k e^{-r^2/2+\alpha r}\,dr,\qquad
 H=1+\frac{\alpha I_d(\alpha)}{d I_{d-1}(\alpha)} .$$ Then $H$ is exactly the threshold $\mathcal H_d(\alpha)$ of Eq. (11) in [@paine].

# 1. The exact mode classification {#the-exact-mode-classification .unnumbered}

If $R\le H$, the sole mode is $e$, a strict global maximum, even at equality. If $R>H$, there is a unique $t_*\in(0,1)$ satisfying $$\alpha=(1-R^{-1})
 \frac{\displaystyle\int_0^\infty u^{d+1}e^{-(R^{-1}/t_*^2+1-R^{-1})u^2/2+\alpha u}\,du}
 {\displaystyle\int_0^\infty u^d e^{-(R^{-1}/t_*^2+1-R^{-1})u^2/2+\alpha u}\,du}.$$ All local maxima are global, and their set is precisely $$\left\{t_* e+\sqrt{1-t_*^2}\,w:\ w\in E_R,\ \|w\|=1\right\}.$$ Thus in dimension $d=3$ the supercritical regime has exactly two modes, since the two transverse eigenvalues have product one and $R>H>1$ forces the larger eigenvalue to be simple. In greater dimensions the mode set is a sphere of dimension $m-1$; bimodality holds exactly when $m=1$ in the supercritical regime.

# 2. Radial integration separates the latitude {#radial-integration-separates-the-latitude .unnumbered}

For a unit direction $y$, put $t=e^\top y$ and $q(y)=y^\top V^{-1}y$. The Gaussian polar-coordinate integral is $$f(y)=C\int_0^\infty r^{d-1}e^{-q(y)r^2/2+\alpha tr}\,dr,\qquad
 C=(2\pi)^{-d/2}e^{-\alpha^2/2}.$$ Here $V^{-1}\mu=\mu$, so this is precisely the source density (7). For fixed $t$, the integrand strictly decreases in $q(y)$ for every $r>0$. For $|t|<1$, write $y=te+\sqrt{1-t^2}\,w$, $w\in e^\perp$, $\|w\|=1$. Then $$q(y)=t^2+(1-t^2)w^\top V^{-1}w\ge a+\delta t^2,\qquad
 a=R^{-1},\quad\delta=1-a,$$ with equality exactly for $w\in E_R$. The product-one constraint on transverse eigenvalues gives $R\ge1$, hence $a>0,\ \delta\ge0$. Since the Rayleigh quotient on a sphere has no nonglobal local minima, every fixed-latitude local maximum must have $w\in E_R$: a noneigenvector has a descending tangent direction for the quotient, while an eigenvector outside the smallest eigenspace of $V^{-1}|_{e^\perp}$ can be rotated toward that eigenspace to strictly decrease its quotient. In the one-dimensional transverse space both unit directions already belong to $E_R$.

It follows that all possible off-pole local modes lie on one of the largest-eigenvalue meridians. The corresponding maximal density at latitude $t$ is $$F(t)=C\int_0^\infty r^{d-1}e^{-(a+\delta t^2)r^2/2+\alpha tr}\,dr,
 \qquad -1\le t\le1.$$ At either pole this is the density itself. The uniform positive quadratic coefficient justifies differentiation by Gaussian domination. In particular $$F'(t)=C\int_0^\infty r^d(\alpha-\delta tr)e^{-(a+\delta t^2)r^2/2+\alpha tr}\,dr.$$ For $t\le0$ the derivative is positive. If $\delta=0$ it is positive everywhere. Otherwise, when $t>0$, rescale $u=tr$ to write its sign as that of $G(t)=\alpha-\delta m(t)$ with $$m(t)=\mathbb E_{\nu_t}U,\qquad
 d\nu_t(u)\propto u^d e^{-(a/t^2+\delta)u^2/2+\alpha u}\,du,\quad u>0.$$ This change of scale leaves only one varying natural parameter: $$m'(t)=\frac{a}{t^3}\operatorname{Cov}_{\nu_t}(U,U^2)>0.$$ The covariance is positive because for independent copies $U,U'$ its double equals $\mathbb E[(U-U')(U^2-U'^2)]>0$. Moreover $m(t)\to0$ at zero, from the original Gaussian integral expression $m(t)=t$ times a continuous finite moment ratio. Thus $G$ decreases strictly from $\alpha$ to $G(1)$. Integration by parts gives $$I_{d+1}=\alpha I_d+d I_{d-1},\qquad
 G(1)=\frac{\alpha-(R-1)d I_{d-1}/I_d}{R}.$$ The identities $$I_d=\alpha I_{d-1}+(d-1)I_{d-2},\qquad \mathcal M_k(\alpha)=e^{-\alpha^2/2}I_k(\alpha)/\sqrt{2\pi}$$ identify the sign threshold with the source's $\mathcal H_d(\alpha)$.

Consequently, if $R\le H$, $F$ increases strictly throughout $(-1,1)$, including the critical equality case. If $R>H$, its derivative changes sign precisely once at $t_*>0$, from positive to negative. By the latitude reduction, these are exactly the stated global maxima. They are all the local maxima: nonmodal latitude points can be improved along their meridian, and the south pole can be improved by raising $t$. Above the threshold the north pole can likewise be improved by moving slightly away from it along a largest-eigenvalue meridian. This proves the classification of every local mode, not merely an upper bound on the density.

# 3. The pole and the multiplicity caveat {#the-pole-and-the-multiplicity-caveat .unnumbered}

The source Proposition 1 describes the north pole as a local minimum when $R>H$. Its calculation (25) is along a largest-eigenvalue meridian. On the full sphere there also exists a transverse eigenvalue $L<1$, since $R>1$ and the product is one. Along its meridian the same derivative formula holds with $a_L=1/L>1,\ \delta_L=1-a_L<0$, and is strictly positive for $t>0$. Moving slightly off the pole along that meridian decreases density, while moving off along the $R$-meridian increases it. Thus the pole is a saddle, not a full-sphere minimum. The intended numerical threshold in dimension three is nonetheless exactly the one-versus-two mode threshold. The literal implication in the conjecture with a full-sphere minimum as antecedent is not contradicted by this saddle observation; it is the complementary nonmaximum threshold interpretation that needs clarification.

For an explicit higher-dimensional example, take $$d=4,\qquad \mu=e_4,\qquad V=\operatorname{diag}(1/4,2,2,1).$$ Here $R=2,\ m=2,\ V\mu=\mu,\ \det V=1$. At $\alpha=0$ we have $I_3(0)=2$ and $I_2(0)=\sqrt{\pi/2}<2$. The ratio $I_3/I_2$ is increasing in $\alpha$ by the variance formula for differentiation of the mean of $r$ under density proportional to $r^2e^{-r^2/2+\alpha r}$. Thus at $\alpha=1$, $$I_4(1)/I_3(1)=1+3I_2(1)/I_3(1)<4,
 \quad H_4(1)<2.$$ The mode set is a full circle $(0,\sqrt{1-t_*^2}\cos\theta,\sqrt{1-t_*^2}\sin\theta,t_*)$, not two isolated maxima. This corrects the unrestricted threshold interpretation, rather than refuting an implication with an impossible full-sphere-minimum antecedent.

# 4. Behavior at the transition {#behavior-at-the-transition .unnumbered}

For fixed $\alpha,d$, write $R_*=H,\ a_*=1/R_*,\delta_*=1-a_*>0$, let $M=I_{d+1}/I_d$, and let $K=\operatorname{Cov}(U,U^2)>0$ under density proportional to $u^de^{-u^2/2+\alpha u}$. At $(t,R)=(1,R_*)$, $$G=0,\qquad G_t=-\delta_*a_*K,\qquad G_R=-a_*^2M.$$ The $R$-derivative of $m(1,R)$ vanishes since $a+\delta=1$. Smoothness of the integrals and the implicit-function theorem give, as $R\downarrow R_*$ from above, $$1-t_*(R)=\frac{a_*M}{\delta_*K}(R-R_*)+O((R-R_*)^2).$$ Thus the transverse displacement of the modes grows as a square root of the excess largest eigenvalue. At equality the loss $F(1)-F(t)$ has positive quadratic leading term in $1-t$, hence quartic in the polar angle along the critical meridian, while the maximum remains strict.

# Scope and prior work {#scope-and-prior-work .unnumbered}

The original paper [@paine] supplies the Gaussian radial representation, threshold and reflection symmetries, the worst-meridian local calculation, and numerical evidence in $d=3$. Our result derives global and local mode geometry, including the repeated-eigenvalue and equality cases, by an exact monotone-expectation argument. Subsequent parameterization and regression studies such as [@yuhuang] address fitting rather than this proof. No assertion is made for a general projected Gaussian with $V\mu\ne\mu$, or for fitted-model speed/accuracy. When $\mu=0$, the source's mean-direction axis is undefined; the centered density reduces to $q(y)^{-d/2}$ up to normalization, and the mode set is the unit sphere of the top eigenspace of $V$, a classical separate case.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the full latitude and eigenspace mode classification, the exact threshold and its critical expansion, and the saddle and modal-ridge corrections. It examined the original paper and subsequent directional-statistics literature and searched modern problem-solution catalogues. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original Proposition 1 threshold and explicit conjecture, radial moment monotonicity, equality case, saddle analysis, repeated-eigenvalue mode set and bifurcation.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
