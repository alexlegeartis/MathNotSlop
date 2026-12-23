# Two questions

Let $f$ be a probability density on $\mathbb R$ with $\kappa_f=\int f^2<\infty$, and let $Q_f$ be the generalized inverse of its cumulative distribution function. Its probability density quantile is the density $$(Tf)(u)=f(Q_f(u))/\kappa_f,\qquad 0<u<1 .$$ When iterating, view $Tf$ as a density on the unit interval. Equalities of densities are up to null sets. An *infinite-order* density is one for which all iterates exist.

In the first version of his paper, Staudte conjectured that every infinite-order density converges under iteration to uniformity (Staudte 2016, sec. 5.3, p. 19, v1). The later paper of Staudte and Xia proved convergence for bounded densities and an exact moment condition for $L^2$ convergence, but recorded no infinite-order counterexample (Staudte and Xia 2018, sec. 3.2). Separately, Staudte and Xia asked whether the map is onto (Staudte and Xia 2018, sec. 4):

> *We conjecture that every almost surely positive density $g$ on $[0,1]$ is a pdQ of a density function …*

# Which densities are in the range?



**Theorem 1**. *A probability density $g>0$ almost everywhere on $(0,1)$ is a density quantile if and only if $1/g\in L^1_{\mathrm{loc}}(0,1)$. An interval-supported realizing density, positive almost everywhere on its support interval, is then unique up to location and positive scale.*





*Proof.* Suppose $g=Tf$. If $U$ is uniform and $X=Q_f(U)$, then $X$ has density $f$, and for $0<a<b<1$, $$\int_a^b\frac{du}{g(u)}
 =\kappa_f\mathbb E\frac{\mathbf{1}_{a<U<b}}{f(X)}
 \le\kappa_f\int_{Q_f(a)}^{Q_f(b)}\mathbf{1}_{f(x)>0}\,dx<\infty .$$ Here $f(X)>0$ almost surely. This argument even allows gaps in the support of $f$. If $f$ is positive almost everywhere on a single support interval, its distribution function is strictly increasing there and the outer inequality is equality with $\kappa_f(Q_f(b)-Q_f(a))$.

Conversely, let $H(u)=\int_{1/2}^u dt/g(t)$. This strictly increasing, locally absolutely continuous function maps $(0,1)$ onto an interval $J$, possibly unbounded. Set $f(H(u))=g(u)$ on $J$, and $f=0$ off $J$. Changing variables gives $\int_{H(a)}^{H(b)} f(x)\,dx=b-a$ and $\int_J f(x)^2\,dx=\int_0^1g(u)\,du=1$. Hence $Q_f=H$ and $Tf=g$. The preceding equality for interval-supported sources fixes the increments of $Q_f$ up to an overall factor, proving uniqueness in that class. ◻



The continuous density $g(u)=4|u-\tfrac12|$ is positive almost everywhere, yet its reciprocal is not integrable across $1/2$; changing its value at that point makes it pointwise positive without changing the obstruction. Conversely, every density continuous and strictly positive throughout $(0,1)$ passes the local test. Without the single-interval positivity condition, uniform densities on $[0,1]$ and $[0,1/2]\cup[1,3/2]$ have the same density quantile but are not location-scale transforms of one another.

# A fixed point and a shift

Let $\Phi$ and $\phi$ be the standard normal distribution and density. For $\sigma>0$ put $$g(u)=\exp\{\sigma\Phi^{-1}(u)-\sigma^2/2\}.$$ Its distribution function is $G(u)=\Phi(\Phi^{-1}(u)-\sigma)$, its squared integral is $e^{\sigma^2}$, and $g(G^{-1}(u))=e^{\sigma^2}g(u)$. Consequently $Tg=g$, a nonuniform infinite-order fixed point.



**Theorem 2**. *For every $1\le p<\infty$, the restriction of $T$ to a compact family in $L^p(0,1)$ is conjugate to the shift $S$ on $[0,1]^{\mathbb Z}$, $(Sa)_j=a_{j+1}$. Each density in this family is strictly increasing, positive and smooth on $(0,1)$ and belongs to every finite $L^p$.*





*Proof.* For a strictly increasing continuous density $g$ on $(0,1)$, $g$ is the quantile of $Y=g(U)$ and $\mathbb EY=1$. Write $Y^{\mathrm{s}}$ for its size-biased version, so $\mathbb Eb(Y^{\mathrm{s}})=\mathbb E[Y b(Y)]$ for bounded measurable $b$. If $X$ has density $g$, then $g(X)$ has law $Y^{\mathrm{s}}$. Therefore the increasing density $Tg$ is the quantile of $Y^{\mathrm{s}}/\mathbb EY^2$.

Choose a nonzero smooth bump $0\le\psi\le1$ supported in $(1/3,2/3)$. For each sequence $a\in[0,1]^{\mathbb Z}$ define $$h_a(z)=1+\sum_{j\in\mathbb Z}a_j\psi(z-j).$$ Let $Z_a$ have density $c_a\phi(z)h_a(z)$, set $m_a=\mathbb Ee^{Z_a}$, and let $g_a$ be the quantile of $Y_a=e^{Z_a}/m_a$. Since $1\le h_a\le2$, all moments are finite and bounded uniformly in $a$ at each order; $m_a$ is bounded away from zero. The smooth positive density of $Y_a$ on $(0,\infty)$ makes $g_a$ smooth and strictly increasing on $(0,1)$. Its integral is $\mathbb EY_a=1$.

Size biasing $Y_a$ weights the density of $Z_a$ by $e^z/m_a$. Now $e^z\phi(z)=e^{1/2}\phi(z-1)$ and $h_a(w+1)=h_{Sa}(w)$: the tilted log variable has law $1+Z_{Sa}$. After exponentiation and division by its new mean, its law is precisely $Y_{Sa}$. Thus $Tg_a=g_{Sa}$.

If $g_a=g_b$ almost everywhere, equality of $Y_a,Y_b$ in law forces $Z_a,Z_b$ to be translates in law. A nonzero translation is impossible because the densities of both are bounded above and below by constant multiples of $\phi$ but $\phi(z-d)/\phi(z)$ is unbounded on one tail when $d\ne0$. At translation zero, $c_a h_a=c_b h_b$; evaluation off all bump supports gives $c_a=c_b$, and the disjoint bumps recover every coordinate of $a$.

Finally if $a^{(n)}\to a$ coordinatewise, dominated convergence for the Gaussian integrals gives weak convergence of $Y_{a^{(n)}}$ to $Y_a$ and convergence of all their moments. Their quantiles converge pointwise on $(0,1)$; the uniform moment of order $p+1$ upgrades this to $L^p$ convergence. The continuous injection of the compact sequence space into $L^p$ is a homeomorphism onto its image, proving the conjugacy. ◻



In particular the iterates can have any prescribed finite minimal period or can be aperiodic. The compact family does not contain the uniform density. Its unbounded densities do not contradict the bounded convergence theorem of Staudte and Xia.

# Related Work

Staudte and Xia (Staudte and Xia 2018) credit A. D. Barbour with the inversion formula when the reciprocal density is integrable on the whole interval; the sharp condition is local. The distribution function in the fixed-point example is the classical shifted-normal distortion (Wang 2000); scaling under size bias of a lognormal law is standard (Arratia, Goldstein, and Kochman 2019). The shift construction uses this exponential tilt but retains independently specified information in every integer translate of a bump.

# AI Usage

OpenAI Dot derived the local range condition, the nonuniform fixed point, and the coding of a two-sided shift, and prepared the exposition.

# AI Reviewers

An independent OpenAI Dot review checked both original formulations, the inverse construction, and the size-bias, injectivity, and compactness arguments for the invariant family.





Arratia, Richard, Larry Goldstein, and Fred Kochman. 2019. “Size Bias for One and All.” *Probability Surveys* 16: 1–61. <https://doi.org/10.1214/13-PS221>.





Staudte, Robert G. 2016. “The Shapes of Things to Come: Probability Density Quantiles.” <https://arxiv.org/pdf/1605.00189v1>.





Staudte, Robert G., and Aihua Xia. 2018. “Divergence from, and Convergence to, Uniformity of Probability Density Quantiles.” *Entropy* 20: 317. <https://doi.org/10.3390/e20050317>.





Wang, Shaun S. 2000. “A Class of Distortion Operators for Pricing Financial and Insurance Risks.” *Journal of Risk and Insurance* 67 (1): 15–36. <https://doi.org/10.2307/253675>.




