# The historical question

Enns and Ehlers (Enns and Ehlers 1978) conjectured that the ball minimizes the variance for this sampling rule. Davy (Davy 1984, 243) explicitly attributes the conjecture to them, proves the disk result, and leaves $n\ge3$ open. Santaló (Santaló 1986, 684) likewise writes:

> The conjecture that the variance is also minimized for the sphere if $n>2$ remains open.

This is not the law of an invariant random line conditioned to meet the body. Kellerer’s 1984 spheroid moment formulas (Kellerer 1984, Eqs. (27), (28), and (33)) already imply that the variance can approach zero in dimension three: at polar-to-equatorial ratio $e\downarrow0$, his second moment scales as $d^2e$ for equatorial diameter $d$, and $d\asymp e^{-1/3}$ at fixed volume. We do not claim a first qualitative refutation. We give a dimension-uniform calculation and distinguish the global answer from the behavior in a neighborhood of the ball.

# The global infimum

Let $\sigma_K$ denote the chord length, $V=|K|$, $S=|\mathbb S^{n-1}|$, and $S_-=|\mathbb S^{n-2}|$. For $\alpha>0$ define $$J_\alpha(K)=\int_K\int_K |x-y|^{\alpha-n}\,dx\,dy,\qquad
 m_\alpha(K)=\mathbb E[\sigma_K^\alpha].$$ Polar integration about $x$ expresses $\alpha J_\alpha$ as the integral of the $\alpha$th power of the forward distance from $x$. Integrating that distance power along each chord of length $\ell$ gives $\ell^{\alpha+1}/(\alpha+1)$, whereas integrating the full-chord length power gives $\ell^{\alpha+1}$. Therefore $$m_\alpha(K)=\frac{\alpha(\alpha+1)}{SV}J_\alpha(K).
 \tag{1}$$ For the unit ball $B$, the offset radius in a fixed direction has density proportional to $r^{n-2}(1-r^2)^{1/2}$ and chord length $2\sqrt{1-r^2}$. The beta integral gives $$\mu_n:=m_1(B)=\frac{2n\Gamma(n/2)}{\sqrt\pi\,\Gamma((n+3)/2)}
              =\frac{8n}{n^2-1}\frac{S_-}{S},
 \qquad m_{2,n}:=m_2(B)=\frac{12}{n+2}.
 \tag{2}$$ It suffices to normalize $V=|B|=S/n$.

For $L>1$ set $T=\operatorname{diag}(L,\ldots,L,L^{1-n})$. Pull a uniform point in $TB$ back to $B$ and a direction $U$ back to $T^{-1}U/|T^{-1}U|$. Rotation invariance of $B$ then makes $\sigma_{TB}$ a product in law of independent copies of $\sigma_B$ and $Q=|T^{-1}U|^{-1}$. With $k=\sqrt{L^{2n}-1}$ and $s=|U_n|$ one has $Q=L/\sqrt{1+k^2s^2}$; the density of $s$ on $(0,1)$ is $c_n(1-s^2)^{(n-3)/2}$ where $c_n=2S_-/S$. After substituting $z=ks$, dominated convergence gives $\mathbb E Q^2\sim(c_n\pi/2)L^{2-n}$, while $\mathbb E Q=O_n(L^{1-n}\log L)$. Thus $$\operatorname{Var}(\sigma_{TB})\sim m_{2,n}\frac{c_n\pi}{2}L^{2-n}\longrightarrow0
 \qquad(n\ge3).$$ No full-dimensional convex body has zero variance. An interior ball supplies long chords. Near a supporting plane whose contact face is a singleton, parallel slices have arbitrarily small diameter, by compactness. Such a support direction exists because the support function is differentiable almost everywhere. Directions tangent to a small slice give short chords through its interior points. Continuity of chord length for interior basepoints (equivalently, of the radial gauge) gives positive probability to separated long and short lengths.

# The cancelled second variation

Write an equal-volume radial path as $$\rho_t(u)^n=1+tF(u),\qquad \int_{\mathbb S^{n-1}}F=0,\qquad
 X_t(u)=\rho_t(u)u,\qquad 0\le t\le1,$$ where $\epsilon=\|F\|_{C^2}$ is sufficiently small. The domains $K_t$ remain strongly convex. The vector surface element is $N_t(v)=\rho_t^{n-1}v-\rho_t^{n-2}\nabla\rho_t$, with flux $\dot X_t\cdot N_t=F/n$. Let $$\begin{split}
 P_t(x)&=\int_{K_t}|x-y|^{\alpha-n}\,dy,\\
 k_t(u,v)&=|X_t(u)-X_t(v)|^{\alpha-n},\\
 L_t(u,v)&=\rho_t(u)^{1-n}\,u\cdot N_t(v).
 \end{split}$$ For $\alpha=1,2$ the successive derivatives are $$\begin{split}
 J'_\alpha(t)&=\frac2n\int F(u)P_t(X_t(u))\,du,\\
 J''_\alpha(t)&=\frac{2}{n^2}\iint F(u)k_t(u,v)
                    [F(v)-F(u)L_t(u,v)]\,du\,dv .
 \end{split}
 \tag{3}$$ The bracket in (3) must remain combined at $\alpha=1$. To justify the derivatives, pull back to $B$ with $ru\mapsto[r+\chi(r)(\rho_t(u)-1)]u$, where $\chi$ is smooth, one near the boundary and zero near the origin. These maps are uniformly bi-Lipschitz and $C^1$-close to the identity. Their Eulerian velocity $V_t$ is Lipschitz. Differentiating the pulled-back kernel is integrable, because the two velocities occur as a difference bounded by a constant times the point separation. This also follows by regularizing $|z|^{\alpha-n}$ as $(|z|^2+\delta^2)^{(\alpha-n)/2}$: for each $\delta>0$ apply the boundary flux formula, and pass to the limit in the differentiated volume integral and in the boundary–volume integral by dominated convergence. This gives the first line of (3). For the moving potential, the differentiated integrand in current coordinates is $$\operatorname{div}_y\bigl(
 |X_t(u)-y|^{\alpha-n}[V_t(y)-V_t(X_t(u))]\bigr).$$ Apply the divergence theorem off a ball of radius $r$ around $X_t(u)$: its extra flux is $O(r^\alpha)$ and vanishes. The boundary term is absolutely integrable due to the velocity difference, and inserting its flux gives the second line of (3). These estimates after pullback give continuity in $t$. At $t=0$ the potential is radially symmetric and $J_\alpha'(0)=0$.

Write $$D(F)=\iint |u-v|^{1-n}(F(u)-F(v))^2\,du\,dv.$$ Multiplying the second line of (3) by $n^2/2$ and symmetrizing yields $-\tfrac12\iint k_t(F(u)-F(v))^2+\iint k_tF(u)^2(1-L_t)$. Uniformly off the diagonal, $k_t/k_0=1+O_n(\epsilon)$. Since $L_t(u,u)=1=L_0(u,u)$ and the derivative in $v$ of $L_t-L_0$ is $O_n(\epsilon)$, one has $|L_t-L_0|\le C_n\epsilon |u-v|$. The extra factor $|u-v|$ is integrable against $k_0$ on the sphere and $L_0=u\cdot v$. Thus $|J_\alpha''(t)-J_\alpha''(0)|\le C_n\epsilon(D(F)+\|F\|_2^2)$ uniformly. The same pullback into the ball gives $\sup_u|P_t(X_t(u))-P_0(u)|=O_n(\epsilon)$ by relative distance and determinant comparison. In particular $|m'_1(t)|\le C_n\epsilon\|F\|_2$ and $|m_1(t)-\mu_n|\le C_n\epsilon$. Using (1) and again (3) to bound $|m_1''(0)|$ gives, for $W(t)=\operatorname{Var}(\sigma_{K_t})$, $$|W''(t)-W''(0)|\le C_n\epsilon(D(F)+\|F\|_2^2).
 \tag{4}$$

# The exact local threshold

For $1<\alpha<n$ the spherical kernel $|u-v|^{\alpha-n}$ has eigenvalue $\lambda_\ell(\alpha)$ on degree-$\ell$ harmonics. By Funk–Hecke (Burchard and Chambers 2020, Eq. (5.7)), consecutive eigenvalues have ratio $(n-\alpha+2\ell)/(n+\alpha+2\ell-2)$. At $\alpha=2$ the constant eigenvalue is $S$ by Newton’s shell theorem, and the ratio telescopes. As $\alpha\downarrow1$, polar integration at $u$ gives $(\alpha-1)\lambda_0(\alpha)\to S_-$. The ratio then gives $$\begin{split}
 A_\ell&=\lim_{\alpha\downarrow1}(\lambda_1-\lambda_\ell)
         = S_-\sum_{j=1}^{\ell-1}\frac1{j+(n-1)/2},\\
 B_\ell&=\lambda_1(2)-\lambda_\ell(2)
         =\frac{2S(n-2)(\ell-1)}{n(2\ell+n-2)}.
 \end{split}
 \tag{5}$$ Indeed each consecutive difference at $\alpha>1$ is the current eigenvalue times $(\alpha-1)/(j+(n+\alpha-2)/2)$. To pass to the harmonic expansion at $\alpha=1$, use the kernels $2^{1-\alpha}|u-v|^{\alpha-n}$, increasing to the critical kernel. Their Dirichlet energies on each harmonic component are $2^{2-\alpha}(\lambda_0-\lambda_\ell)\|F_\ell\|_2^2$. Both the integrals and the nonnegative sums pass to the limit by monotone convergence. Hence $D(F)=2\sum_{\ell\ge1}(A_\ell+2S_-/(n-1))\|F_\ell\|_2^2$. The remaining row term in (3) is integrable since $1-L_0=1-u\cdot v=|u-v|^2/2$. It subtracts the constant-degree versus degree-one gap. Thus (1), (3), and (5) give $$W''(0)=\frac1{n^2SV}
     \sum_{\ell\ge2}(8\mu_nA_\ell-12 B_\ell)\|F_\ell\|_2^2 .
 \tag{6}$$ There is no degree-one contribution.

For $\ell\ge2$ the ratio $A_\ell/B_\ell$ strictly increases to infinity: the ratio of successive increments at $j$ is a positive constant times $x-1/x$ with $x=2j+n-1$, and $A_\ell/B_\ell$ is their weighted mean. By (2) and (5) the sign of the degree-two coefficient is the sign of $(n-1)\mu_n^2-(n-2)m_{2,n}$. Put $R_n=\mu_n^2/m_{2,n}$. Then $R_{n+2}/R_n=(n+2)(n+4)/(n+3)^2<1$, whereas $(n-2)/(n-1)$ increases. The comparison is positive at $n=8,9$ and negative at $n=10,11$, from (2) and the four values $$\mu_8=\frac{1024}{315\pi},\quad \mu_9=\frac{63}{64},\quad
 \mu_{10}=\frac{2048}{693\pi},\quad \mu_{11}=\frac{231}{256}.$$ It follows that in dimensions $n\ge10$ a quadratic mode lowers variance and sufficiently high modes raise it along smooth strongly convex volume-preserving perturbations.

For $3\le n\le9$ the coefficients in (6) dominate positive multiples of $A_\ell$. Translate a sufficiently close radial graph to its centroid; the new radial graph remains $C^2$-close. The centroid identity $\int u(1+F)^{1+1/n}\,du=0$ gives $\|F_1\|_2\le C_n\epsilon\|F\|_2$ by Taylor’s formula and degree-one projection. Since $A_\ell\ge A_2>0$ for $\ell\ge2$, we can absorb the degree-one term and bound $D(F)+\|F\|_2^2\le C_n\sum_{\ell\ge2}A_\ell\|F_\ell\|_2^2$. By (4) and (6), if $\epsilon$ is sufficiently small then $W''(t)$ stays positive for every $t$ unless $F=0$. Since $W'(0)=0$ this proves an actual strict local minimum modulo translations.

# AI Usage

OpenAI Dot traced the variance question, derived the normalized flat-ellipsoid limit and the cancelled Riesz shape derivative, and proved the uniform estimate and spectral threshold. No numerical search or formal verification was used.

# AI Reviewers

An independent OpenAI reviewer checked the moment normalization, flat-ellipsoid scaling, cancellation at the critical kernel, the uniform second-variation estimate, and the exact dimension threshold.





Burchard, Almut, and Gregory R. Chambers. 2020. “A Stability Result for Riesz Potentials in Higher Dimensions.” arXiv:2007.11664. <https://arxiv.org/abs/2007.11664>.





Davy, P. J. 1984. “Inequalities for Moments of Secant Length.” *Zeitschrift für Wahrscheinlichkeitstheorie Und Verwandte Gebiete* 68: 243–46. <https://doi.org/10.1007/BF00531779>.





Enns, E. G., and P. F. Ehlers. 1978. “Random Paths Through a Convex Region.” *Journal of Applied Probability* 15: 144–52. <https://doi.org/10.2307/3213244>.





Kellerer, Albrecht M. 1984. “Chord-Length Distributions and Related Quantities for Spheroids.” *Radiation Research* 98: 425–37. <https://doi.org/10.2307/3576477>.





Santaló, Luis A. 1986. “On the Measure of Line Segments Entirely Contained in a Convex Body.” In *North-Holland Mathematics Library*, 34:677–85.




