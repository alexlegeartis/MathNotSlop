# A bounded polynomial spectrum for stationary Markov processes (2013)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A stationary Markov process with arcsine marginal and orthogonal polynomial regression rates $\alpha_n=1-1/n$ for $n\ge2$ exists precisely when the first rate $\alpha_1$ belongs to $[\log 2-1/2,1]$. A compound Poisson walk on the circle, projected by the cosine map, gives the construction, while Fourier uniqueness proves necessity for every process with this marginal. This answers Szabłowski's prescribed bounded-spectrum question. The same construction allows repeated rates and has an explicit non-harness bridge.

## The question

Szabłowski [Szabłowski (2013/17)](https://arxiv.org/abs/1312.4887v4) studies stationary Markov processes with polynomial conditional moments. In his regular class (RSMPR), the polynomial martingales are built from orthogonal polynomials $h_n$ of degree $n$ and positive correlation indices $\alpha_n$, so that
$$
\mathbb E[h_n(X_t)\mid\mathcal F_{\le s}]
=e^{-\alpha_n(t-s)}h_n(X_s),\quad t>s,
$$
where $\mathcal F_{\le s}$ is the past filtration and $\alpha_0=0$. The source also requires determinate moments, continuous mixed moments, nonsingular covariance matrices at distinct times, and diagonalizable finite structural matrices (see pp. 2–7 of the 2017 version). Absolute continuity in the density expansion of Theorem 1 is an additional hypothesis, not part of the definition.

Szabłowski asks:

> It would be very interesting to know examples of RSMPR processes with say $\alpha_n=O(\sqrt n)$, $\alpha_n=O(n^2)$ or $\alpha_n=1-1/n$ for $n\ge2$.
>
> [Szabłowski (2013), p. 14, Section 3, item (2)](https://arxiv.org/pdf/1312.4887v1#page=14); repeated in [v4 (2017), p. 17](https://arxiv.org/pdf/1312.4887v4#page=17).

We answer the prescribed bounded-spectrum clause. The other orders are classical examples, which we recall below for completeness.

**Theorem.** Let $\mu$ be the arcsine probability measure on $[-1,1]$, with density $1/(\pi\sqrt{1-x^2})$. There exists a stationary regular polynomial-regression Markov process with marginal $\mu$ and rates $\alpha_0=0$, $\alpha_1=a$, $\alpha_n=1-1/n$ for $n\ge2$ if and only if
$$
\log 2-\tfrac12\le a\le1.
$$
In particular $a=1/2$ gives $\alpha_1=\alpha_2$ and a non-harness with the requested bounded rates.

## Circle representation and the sharp first-rate interval

Let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ with uniform probability measure $m(d\theta)=d\theta/(2\pi)$. The law of $\cos\Theta$ for $\Theta$ uniform on $\mathbb T$ is $\mu$. Its orthogonal polynomial basis consists of the Chebyshev polynomials $T_n(x)=\cos(n\arccos x)$, with $T_0=1$ and $\|T_n\|^2_{L^2(\mu)}=1/2$ for $n\ge1$.

Define for $0<|\theta|\le\pi$,
$$
k_a(\theta)=1-\log(2(1-\cos\theta))-2a\cos\theta.
$$
This even periodic function lies in $L^2(m)$ since its only singularity is logarithmic. Using the standard log series, or applying the power-series identity $-2\Re\log(1-re^{i\theta})=2\sum_{n\ge1}r^n\cos(n\theta)/n$ and taking $r\uparrow1$, we obtain its Fourier coefficients
$$
\widehat{k}_a(0)=1,\qquad \widehat{k}_a(\pm1)=1-a,\qquad \widehat{k}_a(\pm n)=1/n,\quad n\ge2.
$$
For rigor, the Abel sums converge in $L^2$ because $\sum 1/n^2<\infty$; their pointwise limit away from $0$ identifies the $L^2$ limit. 

Put $x=\cos\theta\in[-1,1)$. The kernel $1-\log(2(1-x))-2ax$ is strictly convex, with derivative $1/(1-x)-2a$. For $a\le1/4$ its minimum occurs at $x=-1$ and is $1-\log4+2a$. For $a\ge1/4$ its minimum is at $x=1-1/(2a)$, and is $2-2a+\log a$. The latter expression increases up to $a=1/2$ and then decreases strictly, is positive at $a=1/4$ and zero at $a=1$. Hence $k_a\ge0$ a.e. exactly on the asserted interval. At $a=1/2$ specifically $k_a\ge1-\log2>0$. For every admissible $a$ it is positive almost everywhere and integrates to one.

Let $\Theta_t$ be a stationary rate-one compound Poisson random walk on the circle, initially uniform, with independent circular jumps of density $k_a$ relative to $m$. Two-sided stationary version exists, e.g. by the consistent stationary transition kernels, or by a two-sided Poisson process with independent increments and a uniform independent state at zero. Put $X_t=\cos\Theta_t$. The walk is Markov and symmetric under reflection $\theta\mapsto-\theta$; the conditional law of $\cos(\Theta_t)$ given $\Theta_s=\theta$ depends only on $\cos\theta$ because the increment has an even distribution. Thus the image $X_t$ is itself Markov: conditionally on the entire past of the circle process the transition conditional expectation of every bounded Borel function of the image is a function only of $X_s$, and the tower property restricts this to the image past. Stationarity and reversibility follow from circle translation-invariance and symmetry. Orthogonal polynomial regression follows from
$$
\mathbb E[T_n(X_t)\mid\mathcal F_{\le s}]
=\cos(n\Theta_s)\exp((t-s)(\widehat{k}_a(n)-1))
=e^{-\alpha_n(t-s)}T_n(X_s).
$$
This calculation uses the Poisson sum $\sum_{m\ge0}e^{-u}u^m\widehat k_a(n)^m/m!$. Every polynomial is a finite linear combination of Chebyshev polynomials, with exact leading degree preserved because all eigenvalues are nonzero. The structural matrices are simultaneously diagonalizable in the basis $T_0,\ldots,T_n$. Boundedness gives all moments and determinate stationary law; mixed moments are continuous because probability of at least one jump between nearby times is at most the time difference. TLD holds: $\operatorname{Cov}(X_s,X_t)=\tfrac12 e^{-a|t-s|}$, with $a>0$. For any finite increasing list of distinct times this is the covariance of a Gaussian autoregressive chain with independent strictly positive variance innovations $Y_i=e^{-a(t_i-t_{i-1})}Y_{i-1}+\epsilon_i$, $\operatorname{Var}\epsilon_i=(1-e^{-2a(t_i-t_{i-1})})/2$ and independent initial $N(0,1/2)$; thus its matrix is positive definite. Reversibility gives the corresponding backward regression. Thus the polynomial martingales and transitions meet the regularity conditions of the original paper.

Necessity for any such RSMPR with arcsine marginal, not just circle jump models: for any time $t>0$, a version of the transition law on compact $[-1,1]$ satisfies $\int T_n(y)P_t(x,dy)=e^{-t\alpha_n}T_n(x)$ simultaneously for every $n\ge0$ on a set of full $\mu$-measure. Select $x_j\uparrow1$ from this set; compactness gives a weak limit of conditional laws along a subsequence. Polynomial continuity gives Chebyshev moments exactly $e^{-t\alpha_n}$. Push this limit to the circle by mapping $y$ to $\pm\arccos y$ with equal weights, obtaining an even probability $\nu_t$ with Fourier coefficients $e^{-t\alpha_{|n|}}$. Since these coefficients tend to $e^{-t}$ as $n\to\infty$, the bounded Cesàro average $N^{-1}\sum_{n=1}^N\cos(n\theta)$ converges pointwise to $1_{\{0\}}$; dominated convergence proves $\nu_t(\{0\})=e^{-t}$. Thus
$$
\eta_t=(\nu_t-e^{-t}\delta_0)/(1-e^{-t})
$$
is a probability. Its coefficients tend to $1-\alpha_{|n|}$ as $t\downarrow0$. A weak subsequential limit on the compact circle therefore has Fourier coefficients $1$ at zero, $1-a$ at $\pm1$ and $1/n$ at $\pm n$ for $n\ge2$. Uniqueness of Fourier coefficients for finite signed measures (density of trigonometric polynomials in continuous functions) implies it equals $k_a m$, which must be nonnegative. The computed positivity interval proves necessity. No assumption of generator smoothness or continuous transitions is used here.

## Classical examples of the other orders

The same arcsine marginal supports classical Brownian rotation $\Theta_t$ with diffusion generator $d^2/d\theta^2$ on the circle (uniform initial angle), giving exponents $\alpha_n=n^2$. Independent stable subordination by a nonnegative Lévy process $S_u$ with Laplace transform $\mathbb E e^{-z S_u}=e^{-u z^{1/4}}$ gives a symmetric circular convolution semigroup with eigenvalues $e^{-u\sqrt{|n|}}$, hence exact $\alpha_n=\sqrt n$, by evaluating the Brownian multiplier at the random time. Alternatively use a wrapped symmetric 1/2-stable real Lévy process. The projection/reflection, polynomial orthogonality and covariance argument above apply unchanged, and stochastic continuity of these increment laws implies the bounded mixed-moment continuity required in the original paper. These are standard stochastic-process constructions. Szabłowski's later continuous-path paper [Szabłowski (2022/23)](https://arxiv.org/abs/2206.11798v4), Example 5, explicitly gives the arcsine process with quadratic rates. 

## An explicit non-harness bridge

For the bounded-rate example with $a=1/2$, write $q_u(\theta)=e^{-u}\sum_{j=1}^\infty (u^j/j!)k_a^{*j}(\theta)$, where convolution is with respect to the circle probability measure; this is the absolutely continuous part of the increment law, with additional atom $e^{-u}\delta_0$. Indeed $k_a\in L^2$ and $\|k_a*k_a\|_\infty\le\|k_a\|_2^2$ by Cauchy–Schwarz, so all terms $j\ge2$ satisfy the same uniform bound and the series of those terms converges uniformly. Away from angle zero $q_u$ is positive and finite, because $k_a\ge1-\log2$. For $x,y\in(-1,1)$ let $\theta=\arccos x$ and $\phi=\arccos y$. The image transition is
$$
P_u(x,dy)=e^{-u}\delta_x(dy)+r_u(x,y)\mu(dy),\qquad
r_u(x,y)=\tfrac12(q_u(\phi-\theta)+q_u(\phi+\theta)).
$$
This follows because the uniform circle lift of $\mu$ has two angle representatives with equal weights; it holds on the interior, which has full $\mu$-measure. The density $r_u$ is symmetric, positive and finite off the diagonal, and its sole singularity for fixed interior $x$ is logarithmic at $y=x$. In particular the product of the two kernels at distinct $x,y$ is integrable in the bridge integral below (local bounded factors, at most separate logarithmic singularities).

For $s<t<u$, define $b=t-s$, $c=u-t$. With $h_1(x)=\sqrt2 x$, when endpoints $X_s=x$, $X_u=y$ are distinct, the conditional bridge expectation has the explicit version
$$
\frac{e^{-b}h_1(x)r_c(x,y)+e^{-c}h_1(y)r_b(x,y)+\int h_1(z)r_b(x,z)r_c(z,y)\mu(dz)}{r_{b+c}(x,y)}.
$$
This is simply the disintegration of the Markov measure $P_b(x,dz)P_c(z,dy)$ by separating its two atomic cases and absolutely continuous case; Chapman–Kolmogorov gives its denominator. On the diagonal $x=y$ the conditional value is $h_1(x)$, because return to the exact starting cosine after at least one continuous jump has probability zero, whereas no jump has positive probability. The resulting formula holds almost surely given the full exterior filtration $\mathcal F_{s,u}=\sigma(X_v:v\le s\text{ or }v\ge u)$, as the Markov bridge conditional law depends only on its endpoints (verify on finite products of past and future coordinates using the Markov factorization then a monotone class argument). This explicitly gives the requested non-harness bridge, with no truncation or hidden eigen-expansion at the diagonal. Non-harness follows from Theorem 2 of the original paper since $\alpha_2=\alpha_1=1/2\ne2\alpha_1$. 



## Related Work

The general problem of characterizing positive kernels in orthogonal polynomial bases is classical, including the Jacobi Markov sequence theorem of Gasper (see Carlen, Geronimo and Loss [Carlen, Geronimo and Loss (2011)](https://doi.org/10.1016/j.aim.2010.10.024)) and the work of Bakry and Mazet [Bakry and Mazet (2003)](https://doi.org/10.1007/978-3-540-40004-2_2). Szabłowski's later paper on polynomial martingales [Szabłowski (2014/17)](https://arxiv.org/abs/1410.6731), Remark 1 of the 2014 preprint, gives orthogonal polynomial martingales for already existing stationary polynomial-regression processes under appropriate assumptions. This does not prescribe their correlation indices. The contribution here is the logarithmic probability kernel, the exact bounded-rate realization, and the sharp first-rate interval on the arcsine marginal; the general Fourier and orthogonal polynomial machinery is not new.

Szabłowski's Chebyshev generating functions [Szabłowski (2015/19)](https://arxiv.org/abs/1508.04450v3) concern geometric multipliers. His later work on positivity of orthogonal series [Szabłowski (2020/22)](https://arxiv.org/abs/2011.02710v5) gives general background, and Example 5 of his continuous-path paper [Szabłowski (2022/23)](https://arxiv.org/abs/2206.11798v4) gives the arcsine process with quadratic spectrum. Our bounded-spectrum process has an atom in each finite-time transition and is a jump process, so it is distinct from that continuous-path family and the density expansion requiring additional summability assumptions. The other requested orders and the repeated-eigenvalue and bridge companions are not separately counted. No earlier exact prescribed bounded-spectrum answer was found in the literature and recent-result sources inspected through December 2026; no absolute priority is claimed.

## AI Usage

OpenAI Dot developed the construction, classification proof and exposition.

## AI Reviewers

A separate OpenAI Dot agent independently checked all rate and positivity calculations, regularity properties, the bridge, the precise source question and related literature. No human or Lean verification is claimed.

## References

- Paweł J. Szabłowski. On stationary Markov processes with polynomial conditional moments. *Stochastic Analysis and Applications* 35(5), 852–872 (2017). [DOI](https://doi.org/10.1080/07362994.2017.1333006); [arXiv:1312.4887v1](https://arxiv.org/abs/1312.4887v1) (2013), [v4](https://arxiv.org/abs/1312.4887v4) (2017).
- Eric A. Carlen, Jeffrey S. Geronimo and Michael Loss. On the Markov sequence problem for Jacobi polynomials. *Advances in Mathematics* 226, 3426–3466 (2011). [DOI](https://doi.org/10.1016/j.aim.2010.10.024); [arXiv:0805.1046v2](https://arxiv.org/abs/0805.1046v2).
- Dominique Bakry and Olivier Mazet. Characterization of Markov semigroups on $\mathbb R$ associated to some families of orthogonal polynomials. *Séminaire de Probabilités XXXVII*, LNM 1832, 60–80, Springer (2003). [DOI](https://doi.org/10.1007/978-3-540-40004-2_2).
- Paweł J. Szabłowski. Markov processes, polynomial martingales and orthogonal polynomials. *Stochastics* (2017). [DOI](https://doi.org/10.1080/17442508.2017.1311899); [arXiv:1410.6731](https://arxiv.org/abs/1410.6731).
- Paweł J. Szabłowski. On probabilistic aspects of Chebyshev polynomials. *Statistics & Probability Letters* (2019). [DOI](https://doi.org/10.1016/j.spl.2018.08.017); [arXiv:1508.04450v3](https://arxiv.org/abs/1508.04450v3).
- Paweł J. Szabłowski. On positivity of orthogonal series and its applications in probability. *Positivity* 26, Article 19 (2022). [DOI](https://doi.org/10.1007/s11117-022-00883-4); [arXiv:2011.02710v5](https://arxiv.org/abs/2011.02710v5).
- Paweł J. Szabłowski. Stationary, Markov, stochastic processes with polynomial conditional moments and continuous paths. *Stochastics* (2023). [DOI](https://doi.org/10.1080/17442508.2023.2254880); [arXiv:2206.11798v4](https://arxiv.org/abs/2206.11798v4).
