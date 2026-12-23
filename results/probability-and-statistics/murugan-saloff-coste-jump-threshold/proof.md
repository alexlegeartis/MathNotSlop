# Original questions

Let $d$ be graph distance on an infinite, locally finite, connected weighted graph. Write $V_x(r)=\mu(B(x,r))$. The original assumes uniform volume doubling and $V_x(r)\asymp V(r)$, with the vertex weights uniformly comparable to one. The base nearest-neighbor walk satisfies two-sided sub-Gaussian bounds, with the lower bound averaged over consecutive times to allow for parity. Its walk dimension is $\gamma>1$. The symmetric long-range Markov operator $K$ has one-step kernel $k(x,y)\asymp 1/[V(d(x,y))\phi(d(x,y))]$, where $\phi$ is continuous, positive and regularly varying with index $\beta>0$. Let $\zeta$ be an asymptotic inverse of $r^\gamma/\int_0^r s^{\gamma-1}/\phi(s)\,ds$. The two conjectures in (Murugan and Saloff-Coste 2015) are:

> For $\beta<\gamma$, the two-sided estimate (11) holds at all distances. For $\beta\ge\gamma$, $k_n(x,y)\asymp V(\zeta(n))^{-1}$ whenever $d(x,y)\le\zeta(n)$. *Murugan and Saloff-Coste: [2014, Remarks (b), (d)](https://arxiv.org/pdf/1411.2707v1) and [2015, Remarks (d), (f)](https://arxiv.org/pdf/1411.2707). The first display is (10) in the 2014 version.*



**Theorem 1**. *Under the original assumptions, for every integer $n\ge1$ the following estimates hold: $$\begin{array}{ll}
 \displaystyle k_n(x,y)\asymp
   \frac1{V(\zeta(n))}\wedge
   \frac{n}{V(d(x,y))\phi(d(x,y))},
  & 0<\beta<\gamma,\\[6pt]
 \displaystyle k_n(x,y)\asymp \frac1{V(\zeta(n))},
  & \beta\ge\gamma,\quad d(x,y)\le\zeta(n).
\end{array}$$ On the diagonal the second term may be omitted. For $\beta<\gamma$, $\zeta(n)\asymp\phi^{-1}(n)$, the scale used in (11).*

*The bounds also hold with $V_x$ in place of $V$ if the volumes are only doubling, and the base and one-step kernel hypotheses are imposed with $V_x$ in their denominators. In particular, under these centered hypotheses $\|K^{2n}\|_{1\to\infty}\asymp\sup_x V_x(\zeta(n))^{-1}$.*



# Reference walk and its clock

We prove the centered version. By doubling, volumes at centers within a bounded multiple of the radius are comparable. For more distant centers their ratio is at most a fixed power of $1+d(x,y)/r$, which can be absorbed in a sub-Gaussian exponential. Thus the centered formulation is unaffected by switching centers in a jump bound (whose radius is the jump distance) or in the base sub-Gaussian inequalities.

Let $P$ be the base transition and $T=(I+P)/2$. Its kernel $q_j$ satisfies, for $j\ge1$, $$\label{base}
 q_j(x,y)\lesssim
 \frac{\exp[-c(d(x,y)^\gamma/j)^{1/(\gamma-1)}]}
 {V_x(j^{1/\gamma})},\qquad
 q_j(x,y)\gtrsim\frac1{V_x(j^{1/\gamma})}
 \quad(d(x,y)\le c'j^{1/\gamma}).$$ Indeed, write $T^j$ as the binomial average of $P^i$. For $i\ge j/4$ the upper bound follows directly. The indices $1\le i<j/4$ have exponentially small total binomial mass and at most a fixed power of $j$ in volume loss, while the same weaker distance exponential can be factored out. The $i=0$ term contributes only on the diagonal, with coefficient $2^{-j}$. For the lower bound pair consecutive indices in $[j/3,2j/3]$: the binomial weights of each pair are comparable, their combined mass is bounded below, and the base parity-averaged lower bound applies. By decreasing $c'$, finitely many small times use only the positive diagonal of $T$.

Normalize $a_j=C_0/[j\phi(j^{1/\gamma})]$, $j\ge1$, to sum to one, and put $\widetilde K=\sum_{j\ge1}a_jT^j$. For $r=d(x,y)\ge1$, its kernel is comparable to $1/[V_x(r)\phi(r)]$. To see this, split the sum at $r^\gamma$. Above that scale, monotonicity of volume and the positive lower Potter exponent of $\phi$ give a convergent geometric sum on dyadic blocks. Below it, the loss from volume and $\phi$ is at most a fixed power of $r^\gamma/j$, which the distance exponential in <a href="#base" data-reference-type="eqref" data-reference="base">[base]</a> dominates. A fixed sufficiently large multiple of the block $[r^\gamma,2r^\gamma]$ gives the lower bound from the second estimate in <a href="#base" data-reference-type="eqref" data-reference="base">[base]</a>. This proves comparison with $K$ off the diagonal.

Let $S_t$ be a rate-one compound Poisson clock independent of the lazy walk, with jump law $a_j$. The sampled walk has generator $\widetilde K-I$. Set $$\psi(s)=\sum_{j\ge1}a_j(1-e^{-sj}),\qquad
  \Phi(r)=\psi(1)/\psi(r^{-\gamma})\quad(r\ge1).$$ Extend $\Phi(r)=r^\gamma$ for $r\le1$, and write $R(t)=\Phi^{-1}(t)$. We claim $$\label{scale}
 \Phi(r)\asymp\frac{r^\gamma}
 {\int_0^r u^{\gamma-1}/\phi(u)\,du},\qquad
 \mathbb P\{a R(t)^\gamma\le S_t\le b R(t)^\gamma\}\ge\tfrac12$$ for fixed $0<a<b<\infty$ and sufficiently large $t$.

Here are the details at the threshold. Write $\kappa=\beta/\gamma$. For $0<\kappa<1$, the tail of the jump law is asymptotic to $C_0/[\kappa\phi(x^{1/\gamma})]$ at $x\to\infty$. The Laplace-tail identity and Karamata give $\psi(s)\sim C_0\Gamma(1-\kappa)/[\kappa\phi(s^{-1/\gamma})]$. For $\kappa\ge1$, set $m(x)=\sum_{j\le x}j a_j$. This is slowly varying, whether or not its limit is finite, and $x\sum_{j>x}a_j=o(m(x))$. In the borderline case $\kappa=1$, the latter fact follows by summing $j a_j$ from $x/A$ to $x$: this is asymptotic to $C_0[x/\phi(x^{1/\gamma})]\log A$ for each fixed $A>1$, whereas the tail times $x$ is of order $x/\phi(x^{1/\gamma})$. Let $A\to\infty$. For fixed $\delta>0$, the part $j\le\delta x$ of $\psi(1/x)$ equals $m(\delta x)/x$ up to relative error at most $\delta/2$, and the rest is $o(m(x)/x)$. Thus $\psi(1/x)\sim m(x)/x$. Integral comparison with $m(r^\gamma)$ now gives the first assertion of <a href="#scale" data-reference-type="eqref" data-reference="scale">[scale]</a> in the case $\kappa\ge1$; for $\kappa<1$ it follows by Karamata. In particular $\Phi$ is regularly varying with index $\min\{\beta,\gamma\}$, has global weak power growth, and $R(t)\asymp\zeta(t)$.

The Laplace transform of $S_t/R(t)^\gamma$ converges at every positive $u$ to $\exp[-\psi(1)u^{\min\{\kappa,1\}}]$. For $\kappa\ge1$ this is a positive constant limit in law. In either case uniform positive mass in a compact interval $[a,b]\subset(0,\infty)$ follows directly from the Laplace transforms: use $e^{ua}E e^{-uS_t/R(t)^\gamma}$ for the lower tail with $u$ large, and $(1-E e^{-S_t/(bR(t)^\gamma)})/(1-e^{-1})$ for the upper tail with $b$ large. This proves <a href="#scale" data-reference-type="eqref" data-reference="scale">[scale]</a>.

# Killed lower bounds and transfer

Consider $B=B(x_0,r)$, $x,y\in B(x_0,\epsilon R(t))$, and $t\le\Phi(\epsilon r)$, for a small fixed $\epsilon>0$. For $k\in[aR(t)^\gamma,bR(t)^\gamma]$, the free lazy kernel $q_k(x,y)\gtrsim1/V_{x_0}(R(t))$ by <a href="#base" data-reference-type="eqref" data-reference="base">[base]</a>. Killing the walk on exit from $B$ removes density at most $\sup_{z\notin B,\,0\le j\le bR(t)^\gamma}q_j(z,y)$ by first exit and the Markov property. The zero-time term is zero. By symmetry use the upper bound in <a href="#base" data-reference-type="eqref" data-reference="base">[base]</a> centered at $y$. Write $u=j/R(t)^\gamma$; doubling and $d(z,y)\ge(\epsilon^{-1}-\epsilon)R(t)$ give a bound for the removed density of $$\frac{C}{V_{x_0}(R(t))}
 \sup_{0<u\le b}(1+u^{-D/\gamma})
 \exp\!\left[-c\left(\frac{(\epsilon^{-1}-\epsilon)^\gamma}{u}
             \right)^{1/(\gamma-1)}\right]$$ for a fixed doubling exponent $D$. This is an arbitrarily small fraction of the free lower bound when $\epsilon$ is small. A lazy trajectory staying in $B$ through $S_t$ stays in $B$ also when sampled at the clock times. Averaging the killed lower over the clock window gives $p_t^B(x,y)\gtrsim1/V_{x_0}(R(t))$ for the sampled walk. For all bounded $t$, shrink $\epsilon$ to make $x=y=x_0$ the only case and use the no-jump event. This is the killed near-diagonal lower bound $\mathrm{NDL}_\Phi$.

The sampled kernel also satisfies the upper jump smoothness condition: for $d(x,z)\le d(x,y)/2$, its kernels at $(z,y)$ and $(x,y)$ are comparable, by the jump estimates and doubling. Average over the ball about $x$. Now apply Malmquist’s Corollary 1.25 in (Malmquist 2023). On the infinite doubling graph the combination of these two conditions implies a parabolic Harnack inequality, which is stable under comparison of the jump measures. Both forms here are regular pure-jump forms on the same graph with the same measure (the generators are bounded, and finite-support functions are dense). Thus the kernel $H_t$ of $e^{-t(I-K)}$ has $\mathrm{NDL}_\Phi$ and the standard diagonal upper bound. Below the threshold $\Phi\asymp\phi$ at positive graph distances; the same corollary then gives the full two-sided stable-like bounds $HK_\Phi$.

At and above the threshold, the free lower bound extends from $d(x,y)\le cR(t)$ to every fixed multiple of $R(t)$ for large $t$. Divide time into a fixed number $m$ of pieces and a graph geodesic into as many segments. Since $\gamma>1$, $mR(t/m)/R(t)\to m^{1-1/\gamma}$, so $m$ can be chosen to make the segments sufficiently short. Sum over intermediate balls of radius a small fixed multiple of $R(t/m)$ in Chapman–Kolmogorov. Doubling compares all these local volumes and gives a lower bound of order $1/V_x(R(t))$. This includes the full radius $\zeta(t)$.

# Returning to discrete time

Choose $0<\eta<1/2$ with $K(x,x)\ge\eta$ uniformly; this follows from the original jump hypothesis at distance zero. The spectrum of $K$ lies in $[-1+2\eta,1]$. For each integer $a\ge1$, spectral calculus gives $$K^{2a}\le e^{-2a(I-K)}+(1-2\eta)^{2a}I .$$ Therefore $k_{2a}(x,x)\lesssim 1/V_x(R(a))$, absorbing the exponential since $V_x(r)/\mu(x)$ grows at most polynomially. For $n/2\le l\le3n/2$, split $K^{l+1}-K^l$ into an outer factor $K^{\lfloor n/8\rfloor}$ on each side and a central $(K-I)K^{l-2\lfloor n/8\rfloor}$ of operator norm $O(1/n)$. This last bound follows by maximizing $(1-\lambda)|\lambda|^{l-2\lfloor n/8\rfloor}$ on the spectral interval. The outer factors, applied to point densities, have squared $L^2$ norms bounded by the even-time diagonal estimates. Thus each adjacent-time kernel difference is bounded by $$\frac{C}{n\sqrt{V_x(R(n))V_y(R(n))}}.$$ The same argument holds uniformly for the kernel killed in any ball: compression preserves the spectral interval and reduces the nonnegative even-time diagonal. Average the telescoped adjacent differences over a Poisson variable of mean $n$. Its mean absolute deviation is at most $\sqrt n$. Its tail outside $[n/2,3n/2]$ is exponentially small, and a kernel there is always at most $1/\sqrt{\mu(x)\mu(y)}$. Consequently the difference between $k_n$ and $H_n$, also for killed kernels, is $O(n^{-1/2}/\sqrt{V_x(R(n))V_y(R(n))})$. This gives the required discrete near-diagonal estimates and the killed lower bound at large times.

For the full upper bound below the threshold, write $K=(1-p)I+pQ$, with $p=1-\eta$. The kernels of $K^n$ and $e^{-n(I-K)}$ are the binomial and Poisson clock mixtures of $Q$, with the same mean $np$. The ratio of their masses at $j\le n$ is $$e^{np}(1-p)^{n-j}\prod_{i=0}^{j-1}(1-i/n).$$ It is maximized at $j=\lceil np\rceil$ by consecutive ratios. For $z=j/n<1$, its logarithm is bounded by $$n\biggl[p+(1-z)\log(1-p)+\int_0^z\log(1-v)\,dv\biggr]
   -\log(1-z).$$ The bracket has maximum zero at $z=p$. At the maximizing integer, $z\le(1+p)/2<1$ for all large $n$; finitely many other times are absorbed into the constant. Thus $k_n\lesssim H_n$ at every distance.

For the full lower bound, fix large $L$ and consider $d(x,y)>3L R(n)$. The balls $B_x,B_y$ of radius $L R(n)$ about $x,y$ are disjoint. For each $j\in[n/3,2n/3-1]$, use paths that stay in $B_x$ through step $j$, jump from a small ball about $x$ to a small ball about $y$ on step $j+1$, and stay in $B_y$ through $n$. Use small-ball radii $\delta R(n)$, with $\delta$ sufficiently small that the two killed near-diagonal estimates apply at times $j,n-j-1$. The small-ball volume factors cancel the respective killed-kernel denominators. The middle jump has kernel bounded below by $c/[V_x(d(x,y))\phi(d(x,y))]$ uniformly over the two small balls. The events for distinct $j$ are disjoint, since they specify the first exit of $B_x$. Their sum gives the factor $n$ in the far lower bound. At distances $d(x,y)\le3L R(n)$ below the threshold, the full continuous estimate already supplies a free lower bound of order $1/V_x(R(n))$, which survives de-Poissonization. All finitely many small times are handled with one jump and $n-1$ holdings. Finally the even-time operator norm is exactly the supremum of its diagonal by self-adjoint factorization. This proves the theorem.

# Related work and scope

The original paper proves the even-time supremum estimates and credits prior stable-like bounds for $\beta<2$. Murugan and Saloff-Coste later treated the anomalous subcritical range with polynomial volume and power-law jumps, and reported the absence of off-diagonal estimates at and above the threshold (Murugan and Saloff-Coste 2019, Theorem 3.8 and following remarks). The present subcritical statement retains general regularly varying jumps and doubling volumes. Malmquist supplies the stability theorem on atomic spaces. Related mixed-growth estimates of Bae, Kang, Kim and Lee (Bae et al. 2025) use, in their explicit scale theorem, a diffusion on the underlying space; Murugan (Murugan 2026) gives a stable-like characterization via capacity. We do not give matching far-off-diagonal estimates when $\beta\ge\gamma$.

# AI Usage

OpenAI Dot constructed the compound Poisson comparison, proved the critical clock estimate and killed lower bounds, and derived the discrete-time comparison and the disjoint cross-jump lower bound. No numerical experiment or formal proof checker was used.

# AI Reviewers

An independent OpenAI review checked the two original displays, the applicability of Malmquist’s stability theorem, the clock and killed-kernel estimates, spectral de-Poissonization, and the binomial comparison and far-jump argument.





Bae, Joohak, Jaehoon Kang, Panki Kim, and Jaehun Lee. 2025. “Heat Kernel Estimates and Their Stabilities for Symmetric Jump Processes with General Mixed Polynomial Growths on Metric Measure Spaces.” *Journal of Differential Equations*. <https://doi.org/10.1016/j.jde.2025.113377>.





Malmquist, Jens. 2023. “Stability Results for Symmetric Jump Processes on Metric Measure Spaces with Atoms.” *Potential Analysis* 59 (1): 167–235. <https://arxiv.org/abs/2009.10220>.





Murugan, Mathav. 2026. “A Simplified Characterization of Stable-Like Heat Kernel Estimates.” <https://arxiv.org/abs/2602.06388>.





Murugan, Mathav, and Laurent Saloff-Coste. 2015. “Anomalous Threshold Behavior of Long Range Random Walks.” *Electronic Journal of Probability* 20 (74): 1–21. <https://doi.org/10.1214/EJP.v20-3989>.





———. 2019. “Heat Kernel Estimates for Anomalous Heavy-Tailed Random Walks.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 55 (2): 697–719. <https://arxiv.org/abs/1512.02361>.




