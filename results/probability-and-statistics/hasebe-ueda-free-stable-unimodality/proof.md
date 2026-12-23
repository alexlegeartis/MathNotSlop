# Original conjecture

Hasebe and Ueda (Hasebe and Ueda 2018, Conjecture 5.5) conjecture that a finite moment of order $2+\alpha$ ensures large-time unimodality after convolution with a strictly $\alpha$-stable law, separately for classical and free convolution. The following counterexample concerns the free assertion; it does not classify kernels with two-sided support.



**Theorem 1**. *Let $\mu$ be the probability measure proportional to $$\delta_0+\sum_{n\ge1}e^{-4^n}\delta_{-2^n}.$$ It has finite $\int e^{b|x|}\mu(dx)$ for all $b>0$. For every $0<\alpha<1$ and every $t>0$, if $T_t$ is the time-$t$ law of a positive strictly free $\alpha$-stable process, then $\mu\boxplus T_t$ is not unimodal. Its support has infinitely many gaps separating intervals of positive density toward $-\infty$.*



# Analytic inverse

Write $\beta=1-\alpha$. Up to a positive time rescaling, the Voiculescu transform of $T_t$ is $\phi_t(z)=t(-z)^\beta$, where $-z$ is in the lower half-plane (Hasebe and Kuznetsov 2014, Eq. (7) and Cor. 1). For a law $\eta$, set $G_\eta(z)=\int(z-x)^{-1}\eta(dx)$ and $F_\eta=1/G_\eta$. Put $$\rho=\mu\boxplus T_t,\qquad
 H(w)=w+\phi_t(F_\mu(w)).$$ For $\Im z>0$, $H(w)=z$ has a unique solution $w=\omega(z)$ in the upper half-plane and $G_\rho(z)=G_\mu(\omega(z))$. Indeed, addition of Voiculescu transforms (Bercovici and Voiculescu 1993) gives $F_\rho^{-1}=F_\mu^{-1}+\phi_t$ on the branches at infinity. Therefore for $\omega(z)=z-\phi_t(F_\rho(z))$ we have $F_\mu(\omega(z))=F_\rho(z)$ first near infinity and then on the whole upper half-plane by analyticity: $\Im\omega(z)\ge\Im z>0$. For uniqueness, the self-map $w\mapsto z-\phi_t(F_\mu(w))$ has image in $\{\Im w\ge\Im z\}$, so it is not an automorphism and has at most one interior fixed point by the Schwarz lemma.

# A gap and a positive-density interval

Put $a_n=-2^n$ and $g_n=-3\cdot 2^{n-1}$, between $a_{n+1}$ and $a_n$. For every atom $x$ of $\mu$, $|g_n/(g_n-x)|\le3$; for each fixed atom the ratio tends to one. Dominated convergence with the ratio and its square gives $$g_nG_\mu(g_n)\to1,\qquad
 g_n^2(-G_\mu'(g_n))\to1.$$ Thus $F_\mu(g_n)\sim g_n$ and $F_\mu'(g_n)\to1$. For large $n$, $G_\mu$ is negative and strictly decreasing on $[g_n,a_n)$, so $F_\mu$ is negative and increasing there. The function $H(w)=w+t(-F_\mu(w))^\beta$ is real analytic on the same interval, with $$H'(w)=1-t\beta(-F_\mu(w))^{\beta-1}F_\mu'(w).$$ In particular $H'(g_n)\to1$. On the other hand, if $p_n>0$ is the atom mass at $a_n$, then $F_\mu(w)=(w-a_n)/p_n+O((w-a_n)^2)$ there. It follows that $H'(w)\to-\infty$ as $w\uparrow a_n$.

At $h_n=H(g_n)$ the local inverse of $H$ is real on a real interval and has positive derivative. It maps nearby upper-half-plane points to the upper half-plane, as follows by integrating the positive real part of its derivative vertically. Thus it equals $\omega$ there. The transform $G_\rho$ extends analytically with real values on that interval; Stieltjes inversion gives a genuine support gap containing $h_n$.

Now choose $w_0\in(g_n,a_n)$ with $H'(w_0)<0$. The maximum $L_n$ of $H$ on $[g_n,w_0]$ is attained at an interior strict local maximum $w_*$, by the endpoint derivative signs and real analyticity. In a real analytic coordinate $\chi$ with $\chi(w_*)=0$ and $\chi'(w_*)>0$, write $H(w)=L_n-\chi(w)^{2r}$ for an integer $r\ge1$. For small $\varepsilon>0$, take the solution $$\chi(w)=e^{i\pi/(2r)}\varepsilon^{1/(2r)}
 \quad\text{of}\quad H(w)=L_n+\varepsilon .$$ This solution lies in the upper half-plane and extends analytically to nearby $z$, with the same property. By uniqueness it gives the boundary values of $\omega$. Now $\Im G_\mu(w)<0$, so Stieltjes inversion gives positive continuous density on a small interval immediately to the right of $L_n$.

Finally $h_n=g_n+O(2^{n\beta})$ and, by monotonicity of $F_\mu$ on the interval used, $$h_n<L_n\le a_n+t(-F_\mu(g_n))^\beta
              = a_n+O(2^{n\beta}).$$ Since $\beta<1$, for all large $n$ we have $L_{n+1}<h_n<L_n$. After taking the positive-density intervals sufficiently short, the gaps separate them in order all the way to $-\infty$. A unimodal law has interval support. This proves the theorem for every fixed $\alpha,t$ with the same initial law.

# Related Work

Hasebe and Ueda (Hasebe and Ueda 2018) use sparse atomic initial laws to study failure of eventual unimodality without the proposed moment condition. Shmalo (Shmalo 2026) uses the same negative dyadic sites to refute the classical half even with all moments, and separately studies free strong unimodality. We use the sparse sites for the free stable semigroup; the argument instead locates successive real and complex inverses of the free convolution transform. We make no priority claim for the classical counterexample or for the sparse sites.

# AI Usage

OpenAI Dot developed the real-gap and complex-inverse argument, determined the stable transform branch, and checked the distinct classical antecedent and original free statement.

# AI Reviewers

An independent OpenAI agent checked the transform identity, fixed point uniqueness, positive density at the upper-half-plane inverse, separation of the dyadic support gaps, and original question scope.





Bercovici, Hari, and Dan Voiculescu. 1993. “Free Convolution of Measures with Unbounded Support.” *Indiana University Mathematics Journal* 42 (3): 733–73. <https://doi.org/10.1512/iumj.1993.42.42033>.





Hasebe, Takahiro, and Alexey Kuznetsov. 2014. “On Free Stable Distributions.” *Electronic Communications in Probability* 19. <https://doi.org/10.1214/ECP.v19-3443>.





Hasebe, Takahiro, and Yuki Ueda. 2018. “Large Time Unimodality for Classical and Free Brownian Motions with Initial Distributions.” *ALEA, Latin American Journal of Probability and Mathematical Statistics* 15: 353–74. <https://arxiv.org/abs/1710.08240>.





Shmalo, Yitzchak. 2026. “Free Strong Unimodality and a Conjecture of Hasebe and Ueda.” <https://doi.org/10.5281/zenodo.24707920>.




