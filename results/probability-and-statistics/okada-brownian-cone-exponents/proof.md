# Original question

For $d=2,3$, opening $0<\alpha<\pi$, and unit axis $\beta$, let $W=\{z:\beta\cdot z>\cos(\alpha/2)|z|\}$. Write $B$ for standard Brownian motion starting at zero. Okada (Okada 2019, Corollary 2.6) proved that the probability that $x+B_t+K\sqrt t\,e_1$ stays in $W$ up to time $n^2$ is of order $n^{-\xi}$ for the stated interior starting points. He asked:

> “We suggest an open problem concerning the exact values of $\xi(K,\alpha,\beta)$ for any $K>0$, $0<\alpha<\pi$, and $\beta$.” *[Okada, Open Problem 2.8, p. 857 (2019)](https://alea.impa.br/articles/v16/16-31.pdf#page=3)*

# From persistence to an oscillator

Put $D=W-Ke_1$ and let $\gamma$ be standard Gaussian measure. The Dirichlet operator $A_D=-(\Delta-u\cdot\nabla)/2$ on $L^2(D,d\gamma)$ is unitarily equivalent, by multiplication by the square root of the Gaussian density, to the Dirichlet restriction of $${\mathcal{H}}=-\tfrac12\Delta+\tfrac18|u|^2-\tfrac d4 .$$ Write $\lambda_D$ for its bottom. The oscillator form domain embeds compactly into $L^2$: apply Rellich on balls and bound the exterior norm by its confining moment. Killing the Ornstein–Uhlenbeck diffusion on the connected domain $D$ gives a positivity-improving semigroup (use chains of interior balls). Its unit ground state $h_D$ is positive and simple, and the next eigenvalue is strictly higher.

The log-time process $U_s=e^{-s/2}(x+B_{e^s})$ has Ornstein–Uhlenbeck transitions: over a time increment $v$, the conditional mean is $e^{-v/2}U_s$ and the covariance is $(1-e^{-v})I$. By homogeneity of $W$, persistence after Brownian time 1 is exactly survival of $U$ in $D$. The distribution at time 1 on the event of persistence through time 1 has a density $g_x$ with respect to $\gamma$; it is in $L^2(\gamma)$ since it is bounded by the Gaussian likelihood $\exp(x\cdot u-|x|^2/2)$. It has positive mass for any interior $x$, by a uniform Brownian tube around the continuous path $-K\sqrt t\,e_1$ on $[0,1]$.

For persistence to Brownian time $T\ge1$, the spectral theorem therefore gives $$\langle g_x,e^{-(\log T)A_D}1_D\rangle_\gamma
 \sim \langle g_x,h_D\rangle_\gamma\,
       \langle h_D,1_D\rangle_\gamma\,T^{-\lambda_D}.$$ Both factors are strictly positive. Comparison at $T=n^2$ with Okada’s bound proves $\xi=2\lambda_D$.

# Exact finite formulas with certified bounds

Let $H_\nu$, $\nu\in\mathbb N_0^d$, denote the normalized oscillator Hermite functions. Thus $$H_\nu(u)=(2\pi)^{-d/4} e^{-|u|^2/4}
            \operatorname{He}_\nu(u)/\sqrt{\nu!},
 \qquad {\mathcal{H}}H_\nu=(|\nu|/2)H_\nu.$$ For $m=1,2,\ldots$, set $N=4m^3,\ L=(N+1)/2$, and take $a_m$ to be the smallest eigenvalue of the finite matrix $$\left[(|\nu|/2)\delta_{\nu\mu}
    +m\int_{D^c}H_\nu(u)H_\mu(u)\,du\right]_{|\nu|,|\mu|\le N}.$$ Put $b_m=(a_m+L-\sqrt{(L-a_m)^2+4m^2})/2$. Then $$\label{eq:finite}
 \boxed{\displaystyle \xi
        =2\sup_{m\ge1}\max(0,b_m).}$$

To prove this, let $\lambda_m$ be the lowest eigenvalue of ${\mathcal{H}}+m1_{D^c}$ on the full space. The penalty makes $\lambda_m$ increase and $\lambda_m\le\lambda_D$. Normalized minimizers have bounded oscillator form and exterior squared mass at most $\lambda_D/m$. By compactness a subsequence converges strongly in $L^2$ to a unit vector vanishing outside $D$. It has zero trace on the Lipschitz boundary, so is in the extended Dirichlet form domain. Lower semicontinuity then gives $\lambda_m\uparrow\lambda_D$.

Split a trial vector into $v$ in the truncated Hermite span and $w$ in its complement. The full penalized form is bounded below by $$a_m\|v\|^2+L\|w\|^2-2m\|v\|\,\|w\| .$$ The cross term comes only from the bounded penalty. The smallest eigenvalue of this two-by-two form is $b_m$. Also $a_m\le m$ by testing the unpenalized ground state. Thus $b_m\le\lambda_m\le a_m$ and $a_m-b_m\le m^2/(L-a_m)=O(m^{-1})$, proving (1).

For certified upper bounds independent of the outside penalty, take rational finite combinations of tensor tents $\prod_{j=1}^d(1-|u_j-c_j|/h)_+$ on dyadic grids. Keep tents whose closed supporting cube lies strictly inside $D$, as certified by its vertices and convexity. Their oscillator Rayleigh quotients are rational, obtained by integrating polynomial pieces on rational cells. Their running minimum decreases to $\lambda_D$: multilinear interpolation on fine grids approximates compactly supported smooth functions in the form norm, and each set of finitely many coefficients can then be approximated rationally.

For computable $K,\alpha,\beta$, the Gaussian-moment matrices in (1) can be rigorously enclosed by truncating the Gaussian tails and subdividing the bounded integration region. Membership in $D$ is given by the explicit cone inequality. Unresolved boxes converge to a zero-volume boundary, so interval integration gives arbitrary accuracy; the eigenvalue error is at most the matrix operator-norm error. Running the certified lower bounds alongside the rational upper bounds yields an interval of any requested width. This is a terminating prescription for the exact exponent, with no complexity claim.

# The large-drift regimes

Write $e=e_1$. If $e\in W$, put $\delta={\mathrm{dist}}(e,W^c)>0$. The domain $D$ contains the ball of radius $K\delta$ centered at zero, and lies in a supporting halfspace at distance $K\delta$ from zero. For any test $f$ zero outside $D$, Gaussian Poincaré and Cauchy–Schwarz give $\int|\nabla f|^2d\gamma\ge{\mathrm{Var}}_\gamma(f)
 \ge\gamma(D^c)\int f^2d\gamma$. Thus $\lambda_D\ge\gamma(D^c)/2$, where $\gamma(D^c)\ge\overline\Phi(K\delta)$. For an upper bound use a smooth bounded-gradient test equal to one inside radius $K\delta-2$ and zero outside radius $K\delta-1$. Its energy only samples a Gaussian radial tail, and its norm tends to one. The two Gaussian bounds give $$\lim_{K\to\infty}K^{-2}\log\xi(K,\alpha,\beta)=-\delta^2/2.$$

If $e\in\partial W$, the shifted domains increase with $K$. Let $a=\cos(\alpha/2)$ and $n=\beta-ae$. They are contained in the halfspace $n\cdot u>0$. Conversely, using $\beta\cdot(u+Ke)-a|u+Ke|=n\cdot u+O_u(K^{-1})$ shows that their union is the halfspace. By compactly supported tests, the bottoms decrease to the Dirichlet bottom $1/2$ there, which follows from odd reflection and Gaussian Poincaré, with the positive-part normal coordinate giving equality. The bottom is strictly larger for each finite $K$ by positivity of the halfspace ground state on the omitted open region. Thus $\xi(K)>1$ and $\xi(K)\downarrow1$.

If $e\notin\overline W$, put $\delta={\mathrm{dist}}(e,W)>0$, and take $w_0\in\overline W$ closest to $e$. On $D$ the oscillator potential is at least $K^2\delta^2/8-d/4$. For the upper bound choose a fixed ball $B(v,c)\subset W$; the ball of radius $cK^{-1/3}$ centered at $K(w_0-e)+K^{-1/3}v$ lies in $D$, by the cone addition property. A rescaled smooth bump has kinetic cost $O(K^{2/3})$ and potential at most $K^2\delta^2/8+O(K^{2/3})$ there. Therefore $$\xi(K,\alpha,\beta)=K^2\delta^2/4+O(K^{2/3}).$$

# Right-angle check and related work

For a planar wedge of opening $\pi/2$, let $n_1,n_2$ be its orthogonal inward normals. The operator separates on the two intervals $(b_j,\infty)$, $b_j=-K(n_j\cdot e_1)$. On one such interval the decaying oscillator solution is the parabolic cylinder function $D_{2\lambda}$. Thus $\xi=\nu(b_1)+\nu(b_2)$, where $\nu(b)$ is the smallest positive root in order of $D_\nu(b)=0$. This gives $2$ at $K=0$.

The Brownian log-time transformation and one-dimensional square-root-boundary formulas are classical; see Breiman (Breiman 1967). Okada already established existence, exponent bounds and the qualitative interior and exterior large-drift limits. The results here are the certified finite formula in actual translated cones and the quantitative all-regime asymptotics. We do not claim a closed form in arbitrary cones or priority for the general spectral method.

# Dependence on drift strength

Fix a cone and an admissible initial point $x$. The spectral argument also applies to signed $K$, by allowing the drift direction $-e_1$. Let $p_T(K)$ be the survival probability up to Brownian time $T$. For any finite set of positive times, require the positions to belong to the closed convex set $$W_j=\{z:z+\overline B(0,1/j)\subseteq\overline W\}.$$ The constraints are jointly convex in the Brownian positions and $K$. The Gaussian density is log-concave; Prékopa’s marginal theorem (Prékopa 1973, Theorem 6) therefore gives log-concavity in $K$ of the grid survival probability. Use nested grids dense in $[0,T]$ and take a decreasing limit. Path continuity and closedness give survival in $W_j$ on the whole interval. Then let $j$ increase. A continuous path in the open cone on this compact interval has positive distance from its complement, so the increasing limit is $p_T(K)$. The pointwise limits preserve log-concavity. Hence $\xi(K)=-2\lim_{T\to\infty}\log p_T(K)/\log T$ is convex.

In coordinates on the fixed cone $W$, the Dirichlet oscillator is ${\mathcal{H}}-(K/4)(z\cdot e_1)+K^2/8$. The linear potential is infinitesimally form bounded relative to ${\mathcal{H}}$, by the inequality $|z|\le \varepsilon |z|^2+(4\varepsilon)^{-1}$. This is an analytic family on the common confining form domain, and its simple isolated ground eigenvalue is analytic at each real $K$ (Kato 1980, chap. VII, §4). At least one of the directions $e_1,-e_1$ is outside the closed cone, so the exterior quadratic asymptotic rules out an affine exponent. A convex analytic function that is not affine is strictly convex: equality at an interior secant point would force an affine interval.

If $\psi_0$ is the positive normalized oscillator ground state on $W$, the Hellmann–Feynman formula gives $$\xi'(0)=-\tfrac12\int_W (z\cdot e_1)\psi_0(z)^2\,dz.$$ Orthogonal symmetries fixing $\beta$ preserve $\psi_0$. The mean of $z$ in this integral is therefore a positive multiple of $\beta$, since $z\cdot\beta>0$ on $W$. For $K>0$ this gives three cases:

- If $\beta\cdot e_1\le0$, the exponent strictly increases.

- If $0<\beta\cdot e_1<\cos(\alpha/2)$, it strictly decreases to a unique positive minimizer and then strictly increases.

- If $\beta\cdot e_1\ge\cos(\alpha/2)$, it strictly decreases.

The second case uses the negative initial derivative and quadratic growth; the third follows from strict convexity and the finite limit at infinity. In particular, increasing an acute exterior drift first helps persistence and then hinders it.

# AI Usage

OpenAI Dot applied the log-time transformation, derived the Hermite penalty and rational interior bounds, and proved the large-drift estimates, the right-angle check and the strict-convexity classification.

# AI Reviewers

An independent OpenAI research agent checked the original scope, time normalization, killed semigroup, finite spectral enclosures and large-drift arguments. The drift-strength classification was independently checked using the finite-grid convexity limit, the spectral perturbation and the derivative at zero.





Breiman, Leo. 1967. “First Exit Times from a Square Root Boundary.” In *Proceedings of the Fifth Berkeley Symposium on Mathematical Statistics and Probability*, 2, part 2:9–16. University of California Press. <https://projecteuclid.org/euclid.bsmsp/1200513456>.





Kato, Tosio. 1980. *Perturbation Theory for Linear Operators*. 2nd ed. Springer. <https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf>.





Okada, Izumi. 2019. “Cone Exponents of Brownian Motions with Particular Drifts.” *ALEA, Latin American Journal of Probability and Mathematical Statistics* 16: 855–70. <https://doi.org/10.30757/ALEA.v16-31>.





Prékopa, András. 1973. “On Logarithmic Concave Measures and Functions.” *Acta Scientiarum Mathematicarum (Szeged)* 34: 335–43. <https://acta.bibl.u-szeged.hu/14411/1/math_034_335-343.pdf>.




