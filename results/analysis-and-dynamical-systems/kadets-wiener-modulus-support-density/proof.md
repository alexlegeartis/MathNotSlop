# Density of Modulus Support Functionals for the Kadets Moment Body (2019)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

Let $S$ be the norm-closed convex hull of $(z^n)_{n\ge1}$ in complex $c_0$, for $|z|<1$. A nonzero $b\in c_0^*=\ell_1$ is a modulus support functional if it attains $\sup_{x\in S}|b(x)|$ at some $y\in S$. Kadets, López, Martín and Werner asked:

> Are the modulus support functionals for $S$ norm dense in the dual $c_0^*$? *Paraphrase of [Kadets, López, Martín and Werner, Problem 5.1 (2019)](https://arxiv.org/pdf/1905.08272#page=23) (Kadets et al. 2020).*

## Related Work

Golinskii and Kadets constructed nonzero modulus support functionals using Cantor sets and left density open (Golinskii and Kadets 2021, Theorem 4.1 and Remark 4.3). We answer their exact question, not the analogous question for every closed bounded convex subset of $c_0$.



**Theorem 1**. *The modulus support functionals for $S$ are dense in $\ell_1$.*



The point is to peak on a set supporting a Rajchman probability, meaning that its Fourier coefficients tend to zero, while keeping the peaking map arbitrarily close to the identity in the Wiener norm.

## Small Cantor sets with exact spectral decay

Let $1/2<\gamma<1$, fix $a=1/2$, and choose positive $b$ so $\gamma+ab<1$. Choose a rational $0<\lambda<1/2$ with reciprocal not an integer, sufficiently small that $\alpha=\log 2/\log(1/\lambda)<a$ and $\beta=b(a-\alpha)>\alpha/2$. We may also choose $b<1/4$, so $2\beta<1+\alpha$. Take the equal-weight constant-ratio Cantor probability $\nu$ on a translated and scaled copy of the usual set in $[-1/2,1/2]$, with maps corresponding to $\lambda x,\lambda x+(1-\lambda)$ on \[0,1\]. It is Ahlfors $\alpha$-regular: an interval of radius $r$ meeting the set contains, if centered on the set, its cylinder of level $k$ for the least $k$ with $\lambda^k\le r$, giving lower mass $2^{-k}\asymp r^\alpha$; it meets at most a fixed number of level $k$ cylinders (strong separation gaps $(1-2\lambda)\lambda^{k-1}$), giving upper mass $O(r^\alpha)$ for any center. The support has an $h$-neighborhood in a bounded interval of length $O(h^{1-\alpha})$, by the same level cover.

The Bari rational-ratio case of the classical Rajchman criterion (Golinskii and Kadets 2021, sec. 4) says that $\nu$ is Rajchman because $\lambda^{-1}$ is not an integer. Here is a direct proof also giving decay at real frequencies. The characteristic function of the independent Bernoulli expansion $(1-\lambda)\sum_{j\ge0}\varepsilon_j\lambda^j$ has modulus $\prod_{j\ge0}|\cos(\pi T\lambda^j)|$ where $T=(1-\lambda)t/(2\pi)$. If the product were bounded below by $\epsilon>0$ along $|T_i|\to\infty$, the bound $|\cos(\pi v)|\le \exp(-2\operatorname{dist}(v,\mathbb Z)^2)$ would give a common finite bound on the sums of squared distances over $j\ge0$. Choose integers $k_i\to\infty$ such that $|T_i|\lambda^{k_i}\in[1,1/\lambda]$, then pass to a subsequence converging to $T_*>0$ on this scale. On each finite backwards index interval $k_i,k_i-1,\ldots,k_i-M$, pass the distance bound to the limit. In particular $\operatorname{dist}(T_* q^n,\mathbb Z)\to 0$ for $q=1/\lambda=A/B$ in lowest terms, $B>1$. If $m_n$ are the nearest integers, $B m_{n+1}-A m_n$ is an integer tending to zero, hence eventually zero. Iteration forces $B^k\mid m_N$ for all integers $k\ge1$ and fixed sufficiently large $N$, impossible since $m_N>0$. Thus the characteristic function decays at real infinity, preserved by translating and scaling. Let $\mu_\delta$ be the circle pushforward of $\nu$ under $x\mapsto e^{i\delta x}$, where $0<\delta<1/10$. It is Rajchman and supported on $E_\delta$ in $|t|\le\delta/2$; its angular probability has the preceding regularity with factor $\delta^{-\alpha}$ for $r\le\delta$.

## Analytic near-identity peaking map

For $|z|<1$, set $H_\delta(z)=\int(1-z\bar\zeta)^{-a}\,d\mu_\delta(\zeta)$ and $u_\delta(z)=(1+\delta^a H_\delta(z))^{-b}$, using principal powers. Each integrand has argument between $\pm a\pi/2$, so $H_\delta$ and $1+\delta^a H_\delta$ lie there, and $|u_\delta|\le1,\ |\arg u_\delta|\le ab\pi/2$. Off $E_\delta$ the boundary limits are smooth. At $\zeta_0\in E_\delta$, for $\eta=|z-\zeta_0|\le\delta/2$ with $z$ in the closed disk, integrand real part is at least $c \eta^{-a}$ on the support arc $|\zeta-\zeta_0|\le\eta$; its mass is $\gtrsim(\eta/\delta)^\alpha$. Thus $|u_\delta(z)|\le C(\eta/\delta)^\beta$ and it extends continuously by zero on $E_\delta$.

Write $r=\operatorname{dist}(t,\arg E_\delta)$. When $0<r\le\delta$, the same near closest point estimate gives $\Re H_\delta(e^{it})\gtrsim\delta^{-\alpha}r^{\alpha-a}$, allowing constants to cover $r\asymp \delta$. Dyadic annuli of angular radius $2^j r$ about $t$, and $|1-e^{iv}|\asymp|v|$ on the small arcs, give $$|H_\delta'(e^{it})|\lesssim \sum_{j\ge0}(2^jr)^{-a-1}
       \min\{1,\,C(2^jr/\delta)^\alpha\}
 \lesssim \delta^{-\alpha}r^{\alpha-a-1},$$ where the prime can be angular or complex derivative in modulus. Chain rule then yields $$|u_\delta(e^{it})|\lesssim (r/\delta)^\beta,\qquad
 |(d/dt)u_\delta(e^{it})|\lesssim\delta^{-\beta}r^{\beta-1}.$$ For $2\delta\le |t|\le\pi$, the same kernel and first derivative are $O(|t|^{-a})$ and $O(|t|^{-a-1})$. Integrating the derivative of $(1+s\delta^aH_\delta)^{-b}$ for $0\le s\le1$ and using $\Re H_\delta>0$ gives $$|u_\delta-1|\lesssim\delta^a |t|^{-a},\qquad
 |(d/dt)u_\delta|\lesssim\delta^a |t|^{-a-1}.$$

## Wiener convergence, rather than uniform convergence only

Put $F_\gamma(z)=1-(1-z)^\gamma$ and $w_\delta(t)=(1-e^{it})^\gamma(u_\delta(e^{it})-1)$. Choose $1/2<s<\min\{\gamma,\beta+(1-\alpha)/2\}$. We show $\|w_\delta\|_{H^s(\mathbb T)}\to0$. Split with a fixed smooth cutoff $\chi(t/\delta)$, equal one for $|t|\le2\delta$ and zero at $|t|\ge3\delta$. On the local piece, rescale $t=\delta x$. The functions $U_\delta(x)=u_\delta(e^{i\delta x})$ on $[-4,4]$ are uniformly bounded, are zero on the fixed Cantor set $E=\mathrm{supp}(\nu)$, and satisfy $|U_\delta|\lesssim d(x,E)^\beta,\ |U_\delta'|\lesssim d(x,E)^{\beta-1}$ when distance $\le1$; away from it the first derivative is uniformly bounded on the same interval. For $0<h<1/4$, points with $d(x,E)\le2h$ have measure $O(h^{1-\alpha})$ and both translated values are $O(h^\beta)$. On the remaining set the mean value bound is $O(h d(x,E)^{\beta-1})$ because the whole line interval from x to x+h avoids E. Integrating its square on dyadic shells $2^j h<d(x,E)\le2^{j+1}h$ and using tube measure gives $O(h^{2\beta+1-\alpha})+O(h^2)$ because $2\beta<1+\alpha$. This verifies a uniform $H^s$ bound for cutoff times $U_\delta$ by integrating translation differences against $h^{-1-2s}$. Multiplication by a bounded uniform $C^\gamma$ factor preserves this $H^s$ estimate: the extra squared difference is $O(h^{2\gamma})$. The factors $(1-e^{i\delta x})^\gamma/\delta^\gamma=(-ix)^\gamma[(e^{i\delta x}-1)/(i\delta x)]^\gamma$ are of this kind on $[-4,4]$, with compatible principal branch for small $\delta$. Thus the supported rescaled local functions $V_\delta(x)=\chi(x)(1-e^{i\delta x})^\gamma \delta^{-\gamma}(U_\delta(x)-1)$, extended by zero, have uniformly bounded real-line $H^s$ norm. Scaling back, the local torus norm is $O(\delta^{\gamma+1/2-s})$. For completeness this follows by the double-integral fractional norm $\iint |w(t)-w(u)|^2/|t-u|_{\mathbb T}^{1+2s}\,dt\,du$ and the real change of variables, bounding the long-distance part by $O(\|w\|_2^2)$; the local support is separated from the $\pm\pi$ seam.

On the far piece, the preceding pointwise bounds give $|w_\delta(t)|\lesssim\delta^a |t|^{\gamma-a}$ and $|w_\delta'(t)|\lesssim\delta^a |t|^{\gamma-a-1}$. With $a=1/2,\gamma<1$, their $L^2$ norms on $|t|\ge2\delta$ are $O(\delta^a)$ and $O(\delta^{\gamma-1/2})$; the cutoff derivative has the second magnitude too on $2\delta\le|t|\le3\delta$. Hence the far piece goes to zero even in $H^1$. By Parseval and Cauchy–Schwarz, boundedness of $\sum_n(1+n^2)^{-s}$ gives $\|w_\delta\|_A\le C_s\|w_\delta\|_{H^s}\to 0$, where $A$ is the absolute Fourier norm. Analyticity and continuity on the disk closure imply no negative Fourier coefficients (Cauchy’s theorem on radii then uniform radial convergence). Consequently $g_{0,\delta}=1-(1-z)^\gamma u_\delta(z)$ tends to $F_\gamma$ in $A^+$.

For the disk bound, the number $Q=(1-e^{it})^\gamma u_\delta(e^{it})$ has $|\arg Q|\le(\gamma+ab)\pi/2<\pi/2$ when nonzero and $|Q|\le|t|^\gamma$. In a fixed arc around 1 this ensures $|Q|\le2\cos(\arg Q)$ and hence $|1-Q|\le1$, uniformly in $\delta$. Off that arc $u_\delta\to1$ uniformly and $|F_\gamma(e^{it})|<1$ there: $F_\gamma$ has strictly positive Taylor coefficients in every degree $n\ge1$, total sum 1, so equality in the triangle inequality forces $e^{it}=1$. Compactness supplies strict common slack. Thus $|g_{0,\delta}|\le1$ on the circle, and it is an analytic self-map of the open disk by the maximum-modulus principle (nonconstant since converging to nonconstant $F_\gamma$ and $\delta$ small). Also $g_{0,\delta}=1$ on all $E_\delta$. Its value at 0 is $c_\delta=1-(1+\delta^a)^{-b}\in[0,1)$. Set $g_\delta=(g_{0,\delta}-c_\delta)/(1-c_\delta g_{0,\delta})$; the disk automorphism fixes 1 and sends $c_\delta$ to zero. The denominator is invertible in $A^+$ by Neumann series for small $\delta$, since $c_\delta\to0$ and $\|g_{0,\delta}\|_A$ is bounded. The normalization changes the Wiener limit by zero. Finally $\|F_\gamma-z\|_A=2(1-\gamma)$ from the degree-one coefficient and the positive higher-degree coefficients summing to $1-\gamma$. Taking $\gamma$ sufficiently near 1 then $\delta$ sufficiently small yields the desired arbitrary Wiener-closeness.

## Quantifiers and actual modulus attainment

Identify $b=(b_n)\in\ell_1$ with $P_b(z)=\sum_{n\ge1} b_n z^n$ and $\operatorname{sup}_{x\in S}|b(x)|=\operatorname{sup}_{|z|\le1}|P_b(z)|$, by convexity, density of the open disk in the closed disk, and continuity. Given any nonzero polynomial $p$ with $p(0)=0$, choose $|\zeta_0|=1$ maximizing $|p|$. The function $p_\delta(z)=p(\zeta_0 g_\delta(\bar\zeta_0 z))$ vanishes at zero and is arbitrarily close to $p$ in absolute coefficient sum, by the Banach algebra estimate for a finite polynomial (factor the differences of powers). It has supremum exactly $|p(\zeta_0)|>0$, as it is bounded by that value and equals the constant $p(\zeta_0)$ on $\zeta_0 E_\delta$. Let $\widetilde \mu$ be the rotated Rajchman probability supported there, and $y_n=\int \zeta^n d\widetilde\mu$. Then $y\in c_0$ and $y\in S$: for each $0<R<1$, $(R^n y_n)$ is a norm limit of convex combinations of $\phi_{R\zeta}$, since this parametrization on the circle is norm-continuous by uniform geometric decay. As $R\uparrow1$, $(R^n y_n)\to y$ in $c_0$ by using the vanishing tail then pointwise convergence on finitely many coordinates. Interchange of series and integral by absolute convergence shows $p_\delta(y)=\int p_\delta(\zeta)d\widetilde\mu=p(\zeta_0)$, interpreting the left as pairing with its coefficients. It attains the true modulus maximum on S. Polynomials with zero constant are dense in $A^+_0=\ell_1$, so these norm approximations prove the whole density claim including near the zero functional. The mathematical new point is peaking on possibly varying small Rajchman sets with maps *arbitrarily close to the identity in the Wiener norm*, rather than merely the existence of peak maps or families of functions attained by a fixed Rajchman point.

## AI Usage

OpenAI Dot developed the near-identity peak-map construction and its quantitative Sobolev and Wiener estimates. No computer-assisted or Lean verification is used.

## AI Reviewers

A separate OpenAI research agent checked the Rajchman scaling, the Sobolev-to-Wiener estimates, disk-map normalization, and attainment on the exact norm-closed moment body.

## References




Golinskii, Leonid, and Vladimir Kadets. 2021. “Modulus Support Functionals, Rajchman Measures and Peak Functions.” *Revista de La Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas* 115 (1): 52. <https://doi.org/10.1007/s13398-020-00974-5>.





Kadets, Vladimir, Ginés López, Miguel Martín, and Dirk Werner. 2020. “Norm Attaining Operators of Finite Rank.” In *The Mathematical Legacy of Victor Lomonosov: Operator Theory*, 157–87. De Gruyter. <https://arxiv.org/abs/1905.08272>.
