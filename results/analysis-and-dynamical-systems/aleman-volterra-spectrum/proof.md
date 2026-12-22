# Original question

For $g\in\mathrm{BMOA}$, let $T_gf(z)=\int_0^z f(w)g'(w)\,dw$. In Problem 1 of his 2006 Winter School note, published in 2007, Aleman (Aleman 2007) asks whether $\sigma(T_g|H^2)=\{0\}\cup\{\lambda\ne0:e^{g/\lambda}\notin H^2\}$. We refute that formula in a form that does not depend on whether one adds a closure to the right-hand side.

#### The symbol.

For $j\geq1$, put $\theta_j=2^{-j}$, $\Delta_j=\theta_j/16$, $\delta_j=e^{-j^2-10}$ and $\varepsilon_j=\delta_j e^{-j}$. Define $$g(z)=\sum_{j\geq1}g_j(z),\qquad
 g_j(z)=\log(1-(1-\delta_j)e^{-i\theta_j}z)
       -\log(1-(1-\varepsilon_j)e^{-i\theta_j}z)$$ with the principal branches. Each Taylor coefficient of degree $n\ge1$ is bounded by $\min(\delta_j,1/n)$, so $\|g_j\|_{H^2}=O(\sqrt{\delta_j})$. Thus the sum converges in $H^2$ and on compact subsets.

Write $E_j=(\theta_j-\Delta_j,\theta_j+\Delta_j)$ and $J_j=(\theta_j-\delta_j,\theta_j+\delta_j)$ for boundary arcs in angle coordinates. The arcs $E_j$ are disjoint and $\delta_j<\Delta_j/4$. Differentiating the logarithm with respect to radius gives $|g_j^*(t)|\le C\delta_j/\Delta_j$ off $E_j$, and these bounds are summable. This identifies the boundary sum almost everywhere, by $H^2$ convergence and an almost everywhere convergent subsequence. On $E_j$, with $x=t-\theta_j$, the identity $|1-re^{ix}|^2=(1-r)^2+4r\sin^2(x/2)$ gives $$\operatorname{Re}g_j^*(t)=\log\frac{\delta_j+|x|}{\varepsilon_j+|x|}+O(1).$$ The imaginary parts are uniformly bounded, and the sum of all other terms is uniformly bounded there. In particular $g^*$ is bounded off the cores $J_j$ and $|g^*|\le j+C$ on $J_j$.

Each $\operatorname{Re}g_j^*$ has uniformly bounded BMO seminorm: its two terms are rotations of Poisson dilations of the BMO function $\log|1-e^{it}|$. To see the elementary BMO assertion, use the bounded oscillation of this logarithm on arcs at distance at least their length from its singularity, and compare with $\log |I|$ and integrate $|\log(|t|/|I|)|$ on the other short arcs; large arcs follow by integrability. Convolution with a probability kernel preserves the BMO bound. Removing the off-$E_j$ portion changes the function by a bounded amount. On a test arc entirely inside one $E_j$ the resulting truncated sum contains just one term. Otherwise at most two arcs are partly intersected, and each contributes bounded mean oscillation. The fully included arcs together contribute bounded mean absolute value, since $\int_{E_j}|\operatorname{Re}g_j^*|\le C|E_j|$ by the displayed logarithm model, and the $E_j$ are disjoint. The discarded tails have uniformly bounded sum. This proves $g\in\mathrm{BMOA}$.

For every $b>0$, $\int e^{b|g^*|}<\infty$, since $\sum_j\delta_j e^{bj}<\infty$. The real part of $cg$ is the Poisson extension of $\operatorname{Re}(cg^*)$ because $g\in H^2$. Jensen’s inequality for the Poisson average proves $e^{cg}\in H^p$ for every $0<p<\infty$ and $c\in\mathbb C$.

#### The spectrum.

Aleman and Peláez (Aleman and Peláez 2012, Theorem C) characterize the nonzero resolvent parameters by Hardy integrability of $e^{g/\lambda}$ and the $A_\infty$ condition for $w=\exp(p\operatorname{Re}(g^*/\lambda))$. The integrability condition has just been proved. Put $a=p\operatorname{Re}(1/\lambda)$. Up to bounded positive factors, the weight $w$ equals $v_a=1$ off the $J_j$, and $v_a=(\delta_j/(\varepsilon_j+|x|))^a$ on $J_j$.

If $a\ge1$, the average of $\log v_a$ over $J_j$ is bounded uniformly in $j$, but the average of $v_a$ is at least $\tfrac12\log(\delta_j/(2\varepsilon_j))$ for sufficiently large $j$, by integration over $\varepsilon_j\le |x|\le\delta_j/2$. The arithmetic-to-geometric mean ratio is therefore unbounded, ruling out $A_\infty$.

If $a<1$, choose $q>1$ with $a>-(q-1)$. We show $v_a\in A_q$ by bounding the product of the averages of $v_a$ and $v_{-a/(q-1)}$, with the latter raised to $q-1$. Both exponents $b=a,-a/(q-1)$ are below one. Consequently the integral of each $v_b$ on a whole $J_j$ is $O_b(\delta_j)$. If a test arc is not contained in any $E_j$, the fully included $E_j$ have total length at most its length. At each of the at most two partially intersected $E_j$, it either misses $J_j$ or has length at least $\Delta_j-\delta_j$. Both test averages are then bounded.

For an arc inside $E_j$, denote its length by $L$ and its distance from the center by $d$. Replace the model there, up to bounded factors, by $(\max(\delta_j,\varepsilon_j+|x|)/(\varepsilon_j+|x|))^b$. If $d\ge L$ or $\varepsilon_j\ge L$, the base ratio is comparable at all points, and the two powers cancel in the $A_q$ product. If neither condition holds but $L\ge\delta_j/3$, the full core integral bounds both averages. In the remaining case $\varepsilon_j+|x|\le3L<\delta_j$ throughout the arc. Each average is at most $C_b(\delta_j/L)^b$, by integrating $|x|^{-b}$ on $|x|\le2L$ for $b\ge0$, and by $\varepsilon_j+|x|\le3L$ for $b<0$. Again the powers cancel. This proves the claimed $A_q$ bound.

It follows that a nonzero $\lambda$ belongs to the spectrum exactly when $p\operatorname{Re}(1/\lambda)\ge1$, which is the indicated disk condition. Zero also belongs to the spectrum because every $T_g f$ vanishes at zero.

# Related Work

The general local-weight characterization is due to Aleman and Peláez (Aleman and Peláez 2012); our result concerns the failure of the original proposed *global* integrability characterization. Bekker and Cima (Bekker and Cima 2019) discuss positive evidence for the proposed formula, while Limani and Malman (Limani and Malman 2021) study the general spectral geometry and characterize Hardy-space quasinilpotence in terms of the norm closure of $H^\infty$ in $\mathrm{BMOA}$.

# AI Usage

OpenAI Dot constructed the sparse truncated-logarithm symbol and proved the global integrability and local weight estimates using the published resolvent theorem. No computation was used.

# AI Reviewers

A separate OpenAI Dot review checked the exact question, the BMO and Hardy estimates, and the local weight and resolvent arguments.





Aleman, Alexandru. 2007. “Some Open Problems on a Class of Integral Operators on Spaces of Analytic Functions.” In *Topics in Complex Analysis and Operator Theory*, 139–40. Universidad de Málaga. <https://paperzz.com/doc/7120467/some-open-problems-on-a-class-of-integral>.





Aleman, Alexandru, and José Ángel Peláez. 2012. “Spectra of Integration Operators and Weighted Square Functions.” *Indiana University Mathematics Journal* 61 (2): 775–93. <https://doi.org/10.1512/iumj.2012.61.4647>.





Bekker, Miron B., and Joseph A. Cima. 2019. “On a Localization of the Spectrum of a Complex Volterra Operator.” *Methods of Functional Analysis and Topology*. <https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1140.pdf>.





Limani, Adem, and Bartosz Malman. 2021. “Generalized Cesàro Operators: Geometry of Spectra and Quasi-Nilpotency.” *International Mathematics Research Notices*. <https://doi.org/10.1093/imrn/rnaa070>.




