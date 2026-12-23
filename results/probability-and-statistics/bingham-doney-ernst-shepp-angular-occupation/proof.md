# Original questions

Bingham and Doney (Bingham and Doney 1988, 121) ask about the law of the time planar Brownian motion from zero spends in the first quadrant during $[0,1]$, as stated and quoted in the primary follow-up of Ernst and Shepp (Ernst and Shepp 2017, 337). The latter ask for the law for the union of the first and third quadrants, and more generally pose the law for a single angular interval of any given width. See [§2.1](https://arxiv.org/pdf/1602.07605v3#page=2) and [§3, Remark 3](https://arxiv.org/pdf/1602.07605v3#page=8) of their 2016 preprint.

> Another natural problem in two dimensions is to find the law of the occupation time $A_u$ of an interval of length $2\pi u$ around the unit circle. *Ernst and Shepp, [*On occupation times of the first and third quadrants for planar Brownian motion*](https://arxiv.org/pdf/1602.07605v3#page=8), §3, Remark 3 (2016).*

Our formulas give the full law by convergent series and finite error bounds. They are not elementary density formulas.

Let $S$ be a nontrivial finite union of arcs on the unit circle, with both $S$ and its complement having nonempty interiors. Merge adjacent arcs and ignore their finite set of endpoints. Let $C(S)$ be the open cone with directions in $S$. For standard planar Brownian motion $B$ from zero put $$A=\int_0^1 1_{C(S)}(B(t))\,dt .$$ Boundary rays have zero occupation by Fubini, so their inclusion conventions are immaterial.

# Exact finite-matrix prescription

Define $Y_u=e^{u/2}B(e^{-u})$ for $u\ge0$. This is a stationary Gaussian process with covariance $e^{-|u-v|/2}I$, hence the stationary Ornstein–Uhlenbeck process with generator $L=(\Delta-y\cdot\nabla)/2$ and invariant Gaussian probability $\gamma_2$. The deterministic change of time gives $$A=\int_0^\infty e^{-u}1_{C(S)}(Y_u)\,du.$$ Let $N_k$ count successes at $k$ independent $\operatorname{Exp}(1)$ observation times, independent of the whole path. Given $Y$, $N_k$ is $\operatorname{Bin}(k,A)$. The ordered spacings of the observation times are independent exponentials of rates $k,k-1,\ldots,1$. The first position is stationary, so its spacing of rate $k$ disappears from the following product. Let $M$ multiply by $1_{C(S)}$, $W(z)=I+(z-1)M$, and $R_j=j(j-L)^{-1}$. The OU transition averaged over a spacing of rate $j$ is precisely $R_j$. Thus $$\label{pgf}
 P_k(z)=\mathbb E z^{N_k}=
 \langle 1,W(z)R_{k-1}W(z)R_{k-2}\cdots R_1W(z)1\rangle,$$ with just $W$ when $k=1$ and the inner product linear in the second argument.

Write $t=|y|^2/2$, $\theta=\arg(y)$, and $L_m^a$ for the generalized Laguerre polynomials. An orthonormal basis of $L^2(\gamma_2)$ is $$e_{\ell,m}(y)=
 \sqrt{\frac{m!}{(m+|\ell|)!}}\,e^{i\ell\theta}
       t^{|\ell|/2}L_m^{|\ell|}(t),\qquad
 \ell\in\mathbb Z,\quad m\ge0.$$ Orthogonality and completeness follow from the Fourier and Laguerre systems with measure $e^{-t}dt\,d\theta/(2\pi)$. Substitution of the Laguerre equation gives $Le_{\ell,m}=-(m+|\ell|/2)e_{\ell,m}$. Hence $R_j$ is diagonal. To obtain the matrix of $M$, write $a=|\ell|$, $b=|\ell'|$. Its entry between $(\ell,m)$ and $(\ell',m')$ is $$\begin{aligned}
 &\widehat{1_S}(\ell-\ell')\sqrt{\frac{m!m'!}{(m+a)!(m'+b)!}}\\[-1mm]
 &\quad{}\cdot
 \sum_{p=0}^{m}\sum_{q=0}^{m'}
   \frac{(-1)^{p+q}}{p!q!}
   \binom{m+a}{m-p}\binom{m'+b}{m'-q}
   \Gamma\bigl(1+(a+b)/2+p+q\bigr).
\end{aligned}$$ Here $\widehat{1_S}(h)=(2\pi)^{-1}\int_S e^{-ih\theta}d\theta$ is just an endpoint sum for $h\ne0$, or angular measure divided by $2\pi$ at zero. The radial gamma factors come from multiplying the two Laguerre polynomials and integrating each monomial against $e^{-t}dt$. They are integer or half-integer gamma values.

Let $Q_D$ project onto the basis elements with $2m+|\ell|\le D$ and let $P_{k,D}$ be the same product <a href="#pgf" data-reference-type="eqref" data-reference="pgf">[pgf]</a> with all operators compressed by $Q_D$. On $|z|=1$, $W(z)$ is unitary and all the operators in either product have norm at most one. Replacing the $R_j$ in the full product by $Q_D R_j Q_D$ gives the compressed product since its two constant vectors are already in $Q_D L^2$. The error is at most $$\sup_{|z|=1}|P_k(z)-P_{k,D}(z)|
 \le \sum_{j=1}^{k-1}\frac{j}{j+(D+1)/2}
 \le \frac{k(k-1)}{D+1}.$$ Cauchy’s coefficient formula gives the same bound on each coefficient error. All coefficients are real, since the projection commutes with complex conjugation and the polynomial has real values on the real axis.

For real $x$ put $F_{k,D}(x)=\sum_{0\le j\le kx}
[z^j]P_{k,D}(z)$, summing only degrees $j\le k$. For any $\delta>0$ the two bounds are $$\label{cdf}
 F_{k,D}(x-\delta)-E
 \le \mathbb P(A\le x)\le F_{k,D}(x+\delta)+E,\qquad
 E=e^{-2k\delta^2}+\frac{(k+1)k(k-1)}{D+1}.$$ The first term is the one-sided conditional binomial Hoeffding bound; the second is the sum of coefficient errors. With $\delta=k^{-1/4}$ and $D=k^4$, the two brackets converge to the same limit at every $x$, by atomlessness proved below. Thus they can certify any prescribed accuracy by increasing $k$ until the computed bracket is sufficiently small.

# Stieltjes transform

The transform asked for in (Ernst and Shepp 2017, Eq. (3)) also has a direct geometric series. Set $J=2M-I$ and $$c_0=1,\qquad c_m=\mathbb E(2A-1)^m
       =\langle1,J R_{m-1}J\cdots R_1J1\rangle\quad(m\ge1).$$ Indeed the product of the $m$ angular signs at independent exponential observations has conditional mean $(2A-1)^m$. With their finite matrices denoted $c_{m,D}$, the same contraction gives $|c_m-c_{m,D}|\le m(m-1)/(D+1)$. For $\alpha>0$ and $\lambda\ge0$, let $h=\alpha+\lambda/2$ and $r=\lambda/(2\alpha+\lambda)$, so $0\le r<1$. Then $$\mathbb E\frac1{\alpha+\lambda A}
   =\frac1h\sum_{m=0}^\infty (-r)^m c_m.$$ The error on using $c_{m,D}$ through $m=K$ is at most $$\frac1h\left(
       \frac{r^{K+1}}{1-r}+
       \frac{2r^2}{(D+1)(1-r)^3}\right).$$ The first term is the geometric tail since $|c_m|\le1$; the second sums the coefficient bound. In the case of opposite quadrants a quarter-turn sends $A$ to $1-A$, so odd terms vanish.

# No atoms

Choose a ball about an interior point of a boundary ray, away from all other rays and the origin. The line of that ray divides the ball into an occupied and an unoccupied half. The nondegenerate stationary OU process has positive probability of following a polygonal path in the ball visiting both halves, with strict margins, on a fixed short block. The same holds for $e^{-s/2}Y_{n+s}$ on that block, since the deterministic scaling preserves full path support. The stationary OU process is mixing, so some translated block has this property almost surely. On that block $B(e^{-(n+s)})=e^{-n/2}e^{-s/2}Y_{n+s}$. Consequently almost surely there is a rational time interval $[a,b]\subset(0,1)$ over which $B$ stays in a rational ball meeting only this boundary ray and visits both halves. The strict margins allow the rational approximations.

Fix one such interval and ball. Let $n$ be the normal pointing into the occupied side, and $g$ a positive triangular function on $(a,b)$, zero outside, with $\int |g'|^2=1$. Then $B=\widetilde B+Zg n$, where $Z=\int g'(t)n\cdot dB_t$ is standard normal independent of $\widetilde B$. This follows from $\mathbb E[B_tZ]=g(t)n$ and Gaussian independence. For a fixed residual path, any two shifts $z_1<z_2$ satisfying the stated ball and crossing condition give different occupations. In fact $-\widetilde B_t\cdot n/g(t)$ is continuous on $(a,b)$, takes a value below $z_1$ and above $z_2$, and hence spends positive time strictly between them. The cone indicator increases there, never decreases on the interval between the two shifted paths, and is unchanged outside it. Thus among shifts satisfying the condition, at most one has any prescribed occupation. The conditional Gaussian has no atoms. The countable union over interval-ball pairs gives atomlessness of $A$.

# Endpoint exponents

Write $w(S)$ and $w(S^c)$ for the maximum widths of the occupied and unoccupied angular components. Then $$\label{tail}
 \begin{split}
 \lim_{\varepsilon\downarrow0}
 \frac{\log\mathbb P(A\le\varepsilon)}{\log\varepsilon}
     &=\frac{\pi}{2w(S^c)},\\
 \lim_{\varepsilon\downarrow0}
 \frac{\log\mathbb P(A\ge1-\varepsilon)}{\log\varepsilon}
     &=\frac{\pi}{2w(S)}.
 \end{split}$$ In particular the first quadrant has exponents $1/3,1$, and the two opposite quadrants have exponents $1,1$.

To prove the first identity let $K=-L$ and $\kappa_v=\inf\operatorname{spec}(K+vM)$. This increases to the bottom Dirichlet energy $\kappa$ of the OU process in the open unoccupied cone. Dirichlet test functions give $\kappa_v\le\kappa$. Conversely normalized minimizers have bounded OU energy and $v\|Mf_v\|_2^2\le\kappa$. Finite spectral cutoffs from the basis above give compactness in $L^2$ of these bounded-energy sequences. A limit is a unit vector vanishing on the occupied cone; its form energy is lower semicontinuous. Such Gaussian $H^1$ functions are exactly the Dirichlet form domain of the unoccupied sectors, extended by zero. This uses the zero-trace criterion on each Lipschitz sector; a common vertex may be removed by a logarithmic cutoff in the plane, first for bounded functions by truncation, and Gaussian weights are locally equivalent to Lebesgue measure. This proves convergence of $\kappa_v$.

In a wedge of width $w$ the positive function $H(r,\theta)=r^{\pi/w}\sin(\pi\theta/w)$ is harmonic, homogeneous and in the Gaussian Dirichlet form domain. It is an OU eigenfunction at eigenvalue $-\pi/(2w)$. The identity $$\mathcal E(f,f)-\frac{\pi}{2w}\|f\|_2^2
       =\frac12\int H^2|\nabla(f/H)|^2\,d\gamma_2$$ for smooth compactly supported $f$ in the wedge, by integration by parts, confirms it is the first eigenfunction. The union of disjoint sectors takes the smallest such energy, so $\kappa=\pi/(2w(S^c))$.

The survival probability in a widest wedge of the unoccupied cone under a stationary start is at least $c e^{-\kappa T}$ up to time $T$, by the positive overlap of its ground eigenfunction with the constant of that wedge in the killed semigroup. On survival, $A\le e^{-T}$. Conversely put $b=1/\varepsilon$ and $T=(1-\eta)\log b$ with $0<\eta<1$. Then $b e^{-u}$ is at least $b^\eta$ for $0\le u\le T$. Feynman–Kac and the operator norm bound give $$\mathbb P(A\le\varepsilon)\le e\mathbb E e^{-bA}
 \le e\langle1,e^{-T(K+b^\eta M)}1\rangle
 \le e\,b^{-(1-\eta)\kappa_{b^\eta}}.$$ Letting $b\to\infty$ and then $\eta\downarrow0$ proves the first identity of <a href="#tail" data-reference-type="eqref" data-reference="tail">[tail]</a>. Interchanging the cones gives the second. No leading tail prefactor is asserted.

# Related Work

Bingham–Doney and Desbois (Bingham and Doney 1988; Desbois 2007) obtain low-order moments; the latter also treats general wedge angles by perturbation. Zhou (Zhou 2008) gives a correction to the earlier moment calculation. Ernst–Shepp (Ernst and Shepp 2017) derive the Stieltjes-transform characterization but leave an integral matching problem. We instead compute both the transform and the CDF by observing a stationary Gaussian process at ordered exponential times. Pemantle–Peres–Pitman–Yor (Pemantle et al. 2001) study what the realized angular measure reveals about the Brownian path, rather than the distribution of its mass on an arc.

# AI Usage

OpenAI Dot developed the exponential-observation and Laguerre matrix formulas, proved their error bounds and atomlessness, and used the limiting killed OU energies to obtain the endpoint exponents. It checked the original formulations and distinguished the exact finite prescription from the prior moment and transform reductions.

# AI Reviewers

An independent OpenAI review checked the two primary Ernst–Shepp questions, the OU time change and exponential spacings, the finite matrix and concentration errors, the Gaussian shift proof and the cone energy comparison, including the geometric Stieltjes cutoff.





Bingham, N. H., and R. A. Doney. 1988. “On Higher-Dimensional Analogues of the Arc-Sine Law.” *Journal of Applied Probability* 25 (1): 120–31. <https://doi.org/10.2307/3214239>.





Desbois, Jean. 2007. “Occupation Times for Planar and Higher Dimensional Brownian Motion.” *Journal of Physics A: Mathematical and Theoretical* 40 (10): 2251–62. <https://doi.org/10.1088/1751-8113/40/10/002>.





Ernst, Philip A., and Larry Shepp. 2017. “On Occupation Times of the First and Third Quadrants for Planar Brownian Motion.” *Journal of Applied Probability* 54 (1): 337–42. <https://doi.org/10.1017/jpr.2016.104>.





Pemantle, Robin, Yuval Peres, Jim Pitman, and Marc Yor. 2001. “Where Did the Brownian Particle Go?” *Electronic Journal of Probability* 6 (10): 1–22. <https://doi.org/10.1214/EJP.v6-83>.





Zhou, Yang. 2008. “Correction to Bingham and Doney (1988).” *Journal of Applied Probability* 45 (4): 1204–6. <https://doi.org/10.1239/jap/1231340244>.




