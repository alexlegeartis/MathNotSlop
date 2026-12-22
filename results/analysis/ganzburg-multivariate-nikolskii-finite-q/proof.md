# The conjecture

Let $V\subset\mathbb R^m$ be a centrally symmetric convex body centered at zero, and let $D_N$ be a homogeneous constant-coefficient differential operator of order $N\ge0$. Write $\mathcal T_{AV}$ for the trigonometric polynomials with integer frequencies in $AV$ and $B_V$ for entire functions of exponential type $V$, in the sense of (Ganzburg 2020). Let $Q_L=[-L/2,L/2]^m$. For $0<p\le q<\infty$ define the sharp constants $$P_A=\sup_{0\ne T\in\mathcal T_{AV}}
 A^{-N+m/q-m/p}\frac{\|D_NT\|_{L^q(Q_{2\pi})}}{\|T\|_{L^p(Q_{2\pi})}},
 \qquad
 E=\sup_{0\ne g\in B_V\cap L^p(\mathbb R^m)}
      \frac{\|D_Ng\|_{L^q(\mathbb R^m)}}{\|g\|_{L^p(\mathbb R^m)}} .$$ Ganzburg (Ganzburg 2020, Conjecture 1.6) asks whether $\lim_{A\to\infty}P_A=E$. We prove this equality. If the functions and operator coefficients are real, the same proof gives the corresponding real statement.

# Proof

Ganzburg’s Theorem 1.2 gives $E\le\liminf_{A\to\infty}P_A$. For the opposite inequality, given $T\in\mathcal T_{AV}$ write $f(x)=T(x/A)$, with period cube $Q_L$, $L=2\pi A$. Its frequencies belong to $V$, and its unnormalized period-norm ratio $\|D_Nf\|_{L^q(Q_L)}/\|f\|_{L^p(Q_L)}$ is exactly the rescaled ratio defining $P_A$. The uniform Bernstein–Nikolskii bounds in (Ganzburg 2020, Lemma 2.6(b), Eq. (1.17)) give $$\|\partial^\beta f\|_{L^q(Q_L)}
       \le C_\beta\|f\|_{L^p(Q_L)}$$ for each fixed multi-index $\beta$ and large $A$. All constants below can depend on the fixed parameters but not on $T$.

Choose a nonnegative even Schwartz function $\phi$ of integral one and compact Fourier support, for instance the normalized square of the inverse transform of a real even smooth frequency bump. Set $w=\sqrt L$, $\phi_w(x)=w^{-1}\phi(x/w)$, $b=1_{[-L/2,L/2]}*\phi_w$, and $\chi(x)=\prod_{j=1}^m b(x_j)$. Then $0\le\chi\le1$ on the real space and its Fourier support is contained in a fixed multiple of $w^{-1}[-1,1]^m$. For each $r>0$, $$\int_{\mathbb R^m}|\chi^r-1_{Q_L}|=O(L^{m-1}w),
 \qquad
 \int_{\mathbb R^m}|\partial^\gamma\chi|^r
       =O(L^m w^{-r|\gamma|})\quad(\gamma\ne0).$$ In one dimension $1-b$ inside the interval and $b$ outside it are bounded by rapidly decaying tails in the distance from the endpoint divided by $w$. Use $1-u^r\le\max(1,r)(1-u)$ for $0\le u\le1$. Derivatives of order $k$ are bounded by $O(w^{-k})$, with the same rapid tail outside the interval, by convolution with $\phi_w^{(k)}$. The displayed bounds follow by taking products and telescoping.

If $c$ is uniform on $Q_L$, periodicity and Fubini give $$\mathbf E_c\int_{\mathbb R^m}|g(x)|^rW(x-c)\,dx
   = L^{-m}\|g\|_{L^r(Q_L)}^r\int_{\mathbb R^m} W$$ for each periodic $g$ and integrable nonnegative $W$. Apply this first with $g=f,\ r=p$ and $g=D_Nf,\ r=q$, using $W=|\chi^r-1_{Q_L}|$, and normalize by the respective nonzero period-norm powers. A zero derivative makes the desired upper bound trivial. Apply it also to all nonleading Leibniz terms, with $g=\partial^\beta f,\ r=q,\ W=|\partial^\gamma\chi|^q$, $\gamma\ne0$, normalizing now by $\|f\|_{L^p(Q_L)}^q$. Their expected errors are $O(w^{-q|\gamma|})$ by the uniform Bernstein–Nikolskii bound. The sum of all these nonnegative errors has expectation $o(1)$, so a common shift makes each error $o(1)$.

Put $F(x)=\chi(x-c)f(x)$. The shifted-cube integrals equal the period integrals, and the preceding estimates give $$\|F\|_p=(1+o(1))\|f\|_{L^p(Q_L)},\qquad
 \|D_NF\|_q\ge
    (1-o(1))\|D_Nf\|_{L^q(Q_L)}-o(1)\|f\|_{L^p(Q_L)}.$$ For $q<1$, apply the triangle inequality for $q$-th powers to the leading term written as $D_NF$ minus the error. Taking $q$-th roots is uniform on bounded normalized ratios, again by the Bernstein–Nikolskii estimate. This avoids losing a fixed factor.

Because $V$ contains a neighborhood of zero, the frequency support of $F$ is contained in $(1+C/w)V$. Thus $G(x)=F(x/(1+C/w))$ belongs to $B_V\cap L^p(\mathbb R^m)$. Its norm ratio differs from that of $F$ only by the factor $(1+C/w)^{-N+m/q-m/p}=1+o(1)$. Applying the definition of $E$ and taking the supremum over $T$ gives $\limsup P_A\le E$. The cutoff and dilation preserve the real class; the real lower bound is recorded in (Ganzburg 2020, Remark 1.7).

# Related Work

Levin and Lubinsky (Levin and Lubinsky 2015) posed the earlier one-dimensional problem without derivatives. The proof in (DannyExperiments 2026) already uses a slowly varying entire window and a shared shift in that case. The extension here treats general multivariate frequency bodies and controls the product-rule terms for homogeneous differential operators. Ganzburg’s earlier $q=\infty$ theorem is not a new claim of this note.

# AI Usage

OpenAI Dot developed the multivariate extension and the uniform Leibniz-error bounds for ordinary and quasi-norm exponents. The univariate cutoff-and-shift mechanism is credited above.

# AI Reviewers

An independent OpenAI research agent checked the source constants, all changes of scale, the bandwidth and simultaneous shift argument, the subunit exponent case, and the scope of the prior univariate proof.





DannyExperiments. 2026. “Finite-q Levin–Lubinsky Asymptotics for Sharp Nikolskii Constants.” <https://github.com/DannyExperiments/finite-q-nikolskii-constants>.





Ganzburg, Michael I. 2020. “Sharp Constants of Approximation Theory. I. Multivariate Bernstein–Nikolskii Type Inequalities.” *Journal of Fourier Analysis and Applications* 26: 11. <https://doi.org/10.1007/s00041-019-09720-x>.





Levin, Eli, and Doron S. Lubinsky. 2015. “Asymptotic Behavior of Nikolskii Constants for Polynomials on the Unit Circle.” *Computational Methods and Function Theory* 15: 459–68. <https://doi.org/10.1007/s40315-015-0113-3>.




