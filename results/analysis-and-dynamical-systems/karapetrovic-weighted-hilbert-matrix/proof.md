# Original question

Karapetrović’s conjecture, published online in 2017 and in print in 2018, asserts the following (Karapetrović 2018, 516).

> If $1<\alpha+2<p$, then $\|H\|_{A^p_\alpha\to A^p_\alpha}=\frac{\pi}{\sin(\pi(\alpha+2)/p)}$. *[Karapetrović (2017), p. 516](https://doi.org/10.1017/S0017089517000258)*

# Related Work

The author proved the lower bound. Bao, Tian and Wulan recently confirmed equality on additional regions of this parameter domain (Bao, Tian, and Wulan 2026). Wulan, Zhou and Zhu disproved the finite-$p$ conjecture in July 2026: with $a_0=800001/1000000$, their Theorem 1.1 gives strict inequality at $\alpha=a_0p-2$ for every real $p\ge1100000$, using $(1-z^2)^{-4/5}$, a certified scalar estimate, and monotonicity (Wulan, Zhou, and Zhu 2026). A separate problem concerns the Hilbert matrix on the weighted supremum (Korenblum) space with weight $(1-|z|^2)^\gamma$. Dai showed in 2022 that this supremum-space norm exceeds $\pi/\sin(\pi\gamma)$ exactly when $\gamma>\gamma_0$, where $\gamma_0$ is the unique root in $(1/2,1)$ of $(2\gamma_0-1)B(1/2,1-\gamma_0)/2=1$ (Dai 2022, Theorem 3.3); his Theorem 3.1 identifies the witness $(1-z^2)^{-\gamma}$. We use a limiting-to-finite transfer to extend the refutation to every fixed ray above Dai’s threshold, at sufficiently large finite $p$, in the spaces of the original conjecture, without an explicit cutoff. For the direct counterexamples above $\sqrt3-1$, we also give a short self-contained estimate for Dai’s witness.



**Theorem 1**. *For every $\sqrt3-1<\gamma<1$, there exists $p_0(\gamma)$ such that, if $p>p_0(\gamma)$ and $\alpha=\gamma p-2$, then $1<\alpha+2<p$ and $$\|H\|_{A_\alpha^p\to A_\alpha^p}>
  \frac{\pi}{\sin(\pi(\alpha+2)/p)}.$$*



Use normalized disk area $dA$ and $\|f\|_{A_\alpha^p}^p=(\alpha+1)\int_{\mathbb D}|f(z)|^p(1-|z|^2)^\alpha\,dA(z)$. In the source’s bounded range, $H f(z)=\int_0^1 f(t)/(1-tz)\,dt$. For the bounded analytic test functions below, this is also immediate by expanding $1/(1-tz)$ and the analytic Taylor series (their radii exceed 1). Denote $B_\gamma=B(1-\gamma,\gamma)=\pi/\sin(\pi\gamma)$.

# A direct estimate in the weighted supremum norm

Set $f_\gamma(z)=(1-z^2)^{-\gamma}$, using the analytic power with value 1 at 0. Its $(1-|z|^2)^\gamma$-weighted sup norm is exactly 1 by the reverse triangle inequality and equality at 0. For a real $r=1-\varepsilon$ with $0<\varepsilon<1/2$, put $x=1-t$. The radial output is $$I_\varepsilon=\int_0^1
 \frac{x^{-\gamma}(2-x)^{-\gamma}}{\varepsilon+(1-\varepsilon)x}\,dx .$$ Subtract the model$$2^{-\gamma}\int_0^\infty \frac{x^{-\gamma}}{\varepsilon+(1-\varepsilon)x}\,dx=2^{-\gamma}\varepsilon^{-\gamma}(1-\varepsilon)^{\gamma-1}B_\gamma,$$ where the equality follows by scaling $x=\varepsilon u/(1-\varepsilon)$. The difference is $$\int_0^1 \frac{x^{-\gamma}((2-x)^{-\gamma}-2^{-\gamma})}{\varepsilon+(1-\varepsilon)x}\,dx
 -2^{-\gamma}\int_1^\infty\frac{x^{-\gamma}}{\varepsilon+(1-\varepsilon)x}\,dx.$$ On (0,1) the numerator difference is $O(x)$, so the integrand is $O(x^{-\gamma})$ uniformly as $\varepsilon\to0$ (denominator $\ge x/2$). On $(1,\infty)$ use domination by $2x^{-\gamma-1}$. Therefore the difference tends to $C_\gamma$, where $$2^\gamma C_\gamma=\int_0^1 x^{-\gamma-1}\big((1-x/2)^{-\gamma}-1\big)\,dx-\frac1\gamma
 \ \ge\ \frac{\gamma}{2(1-\gamma)}-\frac1\gamma >0$$ for the stated $\gamma$, using $(1-x/2)^{-\gamma}\ge1+\gamma x/2$; the last inequality is equivalent to $\gamma^2+2\gamma-2>0$. For $\gamma=4/5$ the displayed lower bound is $3/4$. Multiplying $I_\varepsilon$ by $(1-r^2)^\gamma=(\varepsilon(2-\varepsilon))^\gamma$ gives $$(1-r^2)^\gamma I_\varepsilon=B_\gamma+2^\gamma C_\gamma\,\varepsilon^\gamma+o(\varepsilon^\gamma);$$ the elementary relative change of the model factor is $O(\varepsilon)$, smaller because $\gamma<1$. Choose and fix $r\in(0,1)$ with weighted output strictly above $B_\gamma$. Subsequently take and fix $\rho<1$ close enough to 1 that the bounded analytic function $f_\rho(z)=(1-\rho z^2)^{-\gamma}$ also gives $$L=(1-r^2)^\gamma H f_\rho(r)> B_\gamma.$$ This follows by monotone convergence of the nonnegative radial integrands, or from domination by the integrable $f_\gamma(t)/(1-rt)$. Its weighted sup norm stays exactly 1 by $|1-\rho z^2|\ge1-\rho|z|^2\ge1-|z|^2$, with equality of the weighted product at zero.

# Transfer to finite $p$

With $\alpha=\gamma p-2$ one has $$\|f_\rho\|_{A_\alpha^p}=(\gamma p-1)^{1/p}
  \big\|(1-|z|^2)^\gamma |f_\rho(z)|\big\|_{L^p(dA/(1-|z|^2)^2)}\ \longrightarrow\ 1.$$ Indeed the function inside the norm is bounded by 1, attains 1 at 0, and is in $L^q(dA/(1-|z|^2)^2)$ for any fixed $q>1/\gamma$ because $f_\rho$ is bounded. Its $L^p$ norms tend to its essential supremum: upper bound from $h^p\le h^q$ and lower bound from a fixed small neighborhood of its maximum, of positive finite measure. The factor $(\gamma p-1)^{1/p}$ tends to 1.

There is also an exact point-evaluation inequality, $(1-r^2)^\gamma|h(r)|\le \|h\|_{A_\alpha^p}$. To see it, the weighted composition $h\mapsto(1-r^2)^\gamma(1-rz)^{-2\gamma}h((r-z)/(1-rz))$ is isometric by the automorphism’s Jacobian and its formula for $1-|\varphi_r(z)|^2$; the analytic weight has $p\gamma=\alpha+2$. Evaluation at 0 has norm 1 by circle submean integrated against the normalized radial measure. Thus $\|H f_\rho\|_{A_\alpha^p}\ge L>B_\gamma$ for every admissible p, and dividing by the input norm tending to 1 proves strict inequality for each sufficiently large p. All p along the ray with $p>1/\gamma$ are admissible, since $1<\gamma p<p$. If a polynomial witness is desired, with $p$ fixed past strictness, Taylor polynomials of $f_\rho$ converge uniformly on the closed disk and preserve strictness for sufficiently high degree by boundedness of H.

#### Relation to the supremum norm.

The same transfer shows$$\liminf_{p\to\infty}\|H\|_{A^p_{\gamma p-2}\to A^p_{\gamma p-2}}\ge\|H\|_{H^\infty_\gamma\to H^\infty_\gamma},$$ where $H^\infty_\gamma$ uses the weight $(1-|z|^2)^\gamma$. For any input of weighted supremum norm one, dilations have weighted supremum norm at most one, are bounded on the closed disk, and converge under $H$ at each fixed evaluation by domination by a constant times $(1-t^2)^{-\gamma}$. Apply the evaluation bound and the finite-$p$ input limit to each dilation, then take the supremum over inputs and evaluation points. In particular, for *every* $\gamma>\gamma_0$, Dai’s supremum-space theorem implies strict inequality in the original conjecture for all sufficiently large finite $p$ on $\alpha=\gamma p-2$. The exact finite-$p$ norm is not computed.

# AI Usage

OpenAI Dot developed the finite-$p$ transfer and derived an elementary positive asymptotic bound for Dai’s earlier supremum-space witness.

# AI Reviewers

A separate AI reviewer checked the sign, the norm transfer, the scope of the conjecture, and the full text of Dai (2022). No computation or Lean verification is used.





Bao, Guanlong, Liu Tian, and Hasi Wulan. 2026. “The Norm of the Hilbert Matrix Operator on Bergman Spaces.” *Canadian Mathematical Bulletin* 69 (4): 1243–58. <https://doi.org/10.4153/S0008439526101751>.





Dai, Jineng. 2022. “Norm of the Hilbert Matrix Operator on the Korenblum Space.” *Journal of Mathematical Analysis and Applications* 514 (1): 126270. <https://doi.org/10.1016/j.jmaa.2022.126270>.





Karapetrović, Boban. 2018. “Norm of the Hilbert Matrix Operator on the Weighted Bergman Spaces.” *Glasgow Mathematical Journal* 60 (3): 513–25. <https://doi.org/10.1017/S0017089517000258>.





Wulan, Hasi, Mengmeng Zhou, and Jian-Feng Zhu. 2026. “Hilbert Matrix Norms on Weighted Bergman Spaces: Even Exponents and a Counterexample to the Beta Formula.” <https://doi.org/10.48550/arXiv.2607.23540>.




