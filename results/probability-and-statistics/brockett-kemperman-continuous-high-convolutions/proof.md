# The question and prior work

Brockett and Kemperman (Brockett and Kemperman 1982, sec. 4, p. 274) propose eventual unimodality on the *full* range $(na,nb)$ under the hypothesis

> *if $f$ is an analytic density on the finite interval $(a,b)$ with only finitely many modes*

Analyticity on the open interval alone imposes no endpoint bound. In their preceding discussion the authors study continuous densities, which, if continuous on all of $\mathbb R$ and compactly supported, are bounded. Both readings are treated below. A unimodal density has a representative nondecreasing to a mode and nonincreasing thereafter. Their own general counterexamples to eventual unimodality are distinct from this restricted question. The discrete, finite-support conjecture formulated alongside it was resolved by Odlyzko and Richmond (Odlyzko and Richmond 1985); we do not claim that result.



**Theorem 1**. *An analytic, strictly convex density on $(0,1)$ can have no unimodal convolution power.*





*Proof.* Draw $U$ uniformly on $(0,1/2)$ and, given $U=u$, let $Z$ have distribution function $x^u$ on $[0,1]$. The equal mixture $X$ of $Z$ and $1-Z$ has density $$f(x)=\int_0^{1/2}u\big[x^{u-1}+(1-x)^{u-1}\big]\,du .$$ It is analytic on $(0,1)$ by local complex extension under the integral. Each integrand is strictly convex, so there is just one interior turning point, a minimum. Its two endpoint peaks are unbounded. Both endpoint intervals of length $v$ have mass at least $(1-\sqrt v)/\log(1/v)$. For the sum $S_n$ of $n$ copies, fix $j$ specified coordinates near $1$ and the remaining $n-j$ near $0$, with $v=\varepsilon/n$. Then $${\mathbb P}(|S_n-j|\le\varepsilon)\ge
 \left(\frac{1-\sqrt{\varepsilon/n}}{\log(n/\varepsilon)}\right)^n
 \quad (j=0,\ldots,n).$$ The ratio to $2\varepsilon$ diverges at every one of these points. An integrable unimodal density is locally essentially bounded away from its single mode; hence no choice of representative makes this law unimodal. ◻





**Theorem 2**. *Let $f$ be a bounded-variation probability density supported in $[0,1]$, with $0,1$ both support points and $f$ monotone near each endpoint. Then all sufficiently high powers $f^{*n}$ are strictly increasing to one mode and strictly decreasing thereafter on $(0,n)$.*



A bounded real analytic density on the support interior with finitely many local modes satisfies these hypotheses: infinitely many reversals of monotonicity would give infinitely many local maxima. Affine change of variables handles arbitrary finite intervals.

# Proof of Theorem <a href="#bounded" data-reference-type="ref" data-reference="bounded">2</a>

We give the two ingredients needed beyond a central limit theorem: a monotonicity estimate near an endpoint where the density increases inward, and uniform control of the central limit theorem under exponential tilts. Write $f_n=f^{*n}$.

#### An increasing left end.

Suppose $f$ is nondecreasing on $[0,2\delta]$. Take a nonnegative $C^1$ function $g$ on $[0,1]$, equal to $1+x$ on $[0,\delta]$ and zero on $[2\delta,1]$; put $C=\|g'\|_\infty$. On the slab $0<s=\sum_i x_i<cn$, at most $cn/\delta$ of the coordinates exceed $\delta$. For $g_i=g(x_i)$ and $G=\sum_i g_i$, we have $G\ge n(1-c/\delta)$ and $$\sum_i g_i'-\frac{\sum_i g_i g_i'}G
 \ge n\big(1-(1+C)c/\delta\big)-C\ge n/2$$ for fixed small $c>0$ and all large $n$. For a smooth nonnegative test function $\varphi$ supported in that slab’s $s$-range, write $-\varphi'(s)=-\sum_i(g_i/G)\partial_i\varphi(s)$. Integrate by parts against $\prod f(x_i)\,dx_i$, extending $f$ by zero. The terms involving $df(x_i)$ are nonnegative, since $g_i$ is supported on the increasing part (including any upward jump at zero). The sum of the remaining divergence terms is at least $1/(2\|g\|_\infty)$ times the original density, by the display. The reciprocal $1/G$ may be continued smoothly below half its slab lower bound. Consequently $f_n'\ge f_n/(2\|g\|_\infty)$ on $(0,cn)$ distributionally. Here $f_n>0$: neighborhoods of $s/n$ have positive density bounded below on a smaller neighborhood, by monotonicity and the support endpoint. For $n\ge4$, $f_n$ is $C^2$ by Fourier decay of a BV density. This proves strict increase.

#### Uniform local normal approximation.

For a compact-in-$L^1$ family of centered unit-variance densities with uniformly bounded variation and third absolute moment, the density $p_n$ of the standardized iid sum and its first two derivatives converge uniformly to the corresponding standard normal derivatives, uniformly over the family. To see this, write $\chi$ for one characteristic function. Near zero, $|\chi(t)|\le 1-c_0t^2$ by uniform Taylor expansion. On every annulus away from zero its modulus is uniformly less than one by compactness, and globally $|\chi(t)|\le C_0/|t|$ by integration by parts. Fourier inversion of $(iu)^j\chi(u/\sqrt n)^n$, $j\le2$, now gives the assertion: small scaled frequencies are dominated by a Gaussian, intermediate ones decay geometrically, and beyond $R\sqrt n$ use $(C_0\sqrt n/|u|)^n$ with $R>C_0$. In particular $p_n'(0)/p_n(0)=o(1)$ uniformly.

#### A positive endpoint value.

If the left limit from inside is positive, tilt by $e^{-hx}$, $h\ge1$, and rescale to $hX$. The resulting density on $\mathbb R_+$ is proportional to $e^{-y} f(y/h)$. As $h\to\infty$ it converges in $L^1$ and in each moment to the unit exponential law, by dominated convergence. Its variation is uniformly bounded by the product rule; the normalizing denominators are bounded away from zero. The laws depend continuously on $h$ in $L^1$ and moments, so their standardized versions satisfy the preceding uniform approximation, with unstandardized standard deviations $s_h$ bounded above and below. For every $s/n$ from zero to the mean of the tilt at $h=1$, choose $h$ so $s/n$ is the tilted mean of $X$ (the derivative of the tilt mean with respect to the natural parameter is its positive variance). Undoing the tilt and scaling at this point gives $$\frac{f_n'(s)}{f_n(s)}
 =h\left(1+\frac{p'_{n,h}(0)}{s_h\sqrt n\,p_{n,h}(0)}\right)>0$$ for large $n$. Thus the left end is covered: a nonnegative density monotone next to a true support endpoint either increases inward or has a positive interior limit. Reflect the argument at the right end.

#### The interior.

In the remaining compact range of $s/n$ in $(0,1)$, write $s=n\mu(t)$ for the mean $\mu(t)$ under tilt $e^{tx}$, where $t$ ranges over a compact interval. The standardized tilts form an $L^1$-compact family with uniform BV and moment bounds. Undoing this tilt at $s$ gives $f_n'(s)/f_n(s)=-t+o(1)/(\sigma_t\sqrt n)$ uniformly, with $\sigma_t^2=\mu'(t)$ bounded above and below. Thus the sign is that of $-t$ whenever $|t|\ge c_1/\sqrt n$, for any fixed $c_1>0$. Choose $c_1$ small so that the middle window lies within $|s-n\mu(0)|<\sigma_0\sqrt n/2$. There the untilted second-derivative approximation gives $f_n''<0$, because the normal density has negative second derivative on $[-1/2,1/2]$. Opposite derivative signs at the two ends of the window now give exactly one zero in it. Together with the endpoint bounds this proves the theorem.

# AI Usage

OpenAI Dot developed the counterexample, the coordinatewise integration-by-parts estimate and the tilted normal-approximation proof, and drafted the note.

# AI Reviewers

Separate AI reasoning passes checked the original wording, both endpoint arguments, the convolution singularities and the derivative estimates. No human or proof-assistant verification is claimed.





Brockett, Patrick L., and J. H. B. Kemperman. 1982. “On the Unimodality of High Convolutions.” *Annals of Probability* 10 (1): 270–77. <https://doi.org/10.1214/aop/1176993933>.





Odlyzko, A. M., and L. B. Richmond. 1985. “On the Unimodality of High Convolutions of Discrete Distributions.” *Annals of Probability* 13: 299–306. <https://www-users.cse.umn.edu/~odlyzko/doc/arch/unimodal.convolut.pdf>.




