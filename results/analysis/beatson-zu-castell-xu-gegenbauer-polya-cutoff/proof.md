# Question

For $\lambda,\delta>0$, set $$F_n^{\lambda,\delta}(t)=\int_0^t(t-\theta)^\delta C_n^\lambda(\cos\theta)
     (\sin\theta)^{2\lambda}\,d\theta,\quad 0<t\le\pi .$$ Conjecture 1.4 of (Beatson, Castell, and Xu 2014), repeated as Conjecture 6.1 in (Cohl 2016), asks for strict positivity uniformly in degree and cutoff. Prior results include integer-parameter and other special cases (Beatson, Castell, and Xu 2014; Xu 2017; Feng and Ge 2022).



**Theorem 1**. *For every real $\lambda>0$ and $\delta>0$, $F_n^{\lambda,\delta}(t)>0$ for all $n\ge0$ and $0<t\le\pi$ if and only if $\delta\ge\lambda+1$. Below that cutoff there are negative integrals for arbitrarily large degrees.*



# Cap overlaps for arbitrary real positive parameters

Let $P_n=C_n^\lambda/C_n^\lambda(1)$. Use the probability measure on the unit disk with density $Z_\lambda^{-1}(1-u^2-v^2)^{\lambda-1}$. The marginal $\mu_\lambda$ of $u$ is the Gegenbauer measure. Conditional $v=\sqrt{1-u^2}\,w$, the density of $w$ is proportional to $(1-w^2)^{\lambda-1}$. The classical product formula is $$\mathbb E_wP_n(u\cos\theta+\sqrt{1-u^2}\sin\theta\,w)
 =P_n(u)P_n(\cos\theta).$$ It follows at positive half-integer $\lambda$ by spherical harmonic addition, and both sides are rational in $\lambda$ at fixed $n$ (use $\mathbb E w^{2k}=(1/2)_k/(\lambda+1/2)_k$), so it holds for all real $\lambda>0$. The conditional operator is an $L^2(\mu_\lambda)$ contraction by rotation invariance, so $|P_n|\le1$.

Put $f_r=1_{[\cos r,1]}$ for $0<r<\pi/2$, and $K_r(\theta)=\mathbb E[f_r(u)f_r(u\cos\theta+v\sin\theta)]$. If $f_r=\sum a_nP_n$ in $L^2(\mu_\lambda)$, the product formula yields $$K_r(\theta)=\sum_{n\ge0}a_n^2\|P_n\|_2^2 P_n(\cos\theta).$$ The identity follows by $L^2$ approximation and the contraction. The resulting series converges uniformly by Parseval and $|P_n|\le1$. Its coefficients are nonnegative; for each fixed degree they are strictly positive for sufficiently small $r$ by $P_n(1)=1$ and continuity.

At disk radius $v_0\ge\cos r$, the angular intersection length is $(2\arccos(\cos r/v_0)-\theta)_+$. Radial integration and differentiation give $$-K'_r(\theta)=\frac{1}{2\lambda Z_\lambda}
 [1-\cos^2r/\cos^2(\theta/2)]_+^\lambda.$$ Writing $b=\tan^2r$ and $s=\tan^2(\theta/2)$ gives a positive constant times $(1+b)^{-\lambda}(b-s)_+^\lambda$. Because $K_r(\pi)=0$, the kernels $$G_b(\theta)=\int_\theta^\pi (b-\tan^2(v/2))_+^\lambda\,dv$$ are positive multiples of cap overlaps. In every fixed degree their coefficients are positive for sufficiently small $b>0$.

# A Stieltjes-power mixture

Put $h(s)=2\arctan\sqrt{s}$. The derivative $h'(s)=1/[\sqrt{s}(1+s)]$ is the Laplace transform of $tk(t)$, with $k(t)=(\pi t)^{-1/2}\int_0^1(1-z)^{-1/2}e^{-tz}dz$ by gamma-integral convolution. Expanding $t^{-1/2}$ as its Laplace integral gives $k(t)=\int e^{-ta}dm(a)$ for a positive measure on $a>0$. Integrating yields $h(s)=\int s/[a(s+a)]\,dm(a)$ and $\int dm(a)/a=\pi$. In particular $$H_R(s)=\frac{h(R)-h(s)}{R-s}=\int\frac{dm(a)}{(R+a)(s+a)},\quad
 \pi-h(s)=\int\frac{dm(a)}{s+a}$$ are Stieltjes functions.

Every positive power $H^\lambda$ of a positive Stieltjes function has nonnegative Taylor coefficients in $H(s_0-x)^\lambda$ for $|x|<s_0$. To prove this, normalize $H(s_0-x)/H(s_0)$ as an average of $(1-zx)^{-1}$, with $0\le z\le1/s_0$. Approximate by finite positive sums on $z>0$, uniformly on compact subsets of the disk. The finite functions in $s$ have poles $-a_i$ and zeros $-b_i$ interlacing, $a_i<b_i<a_{i+1}$, by strict monotonicity between poles. The logarithmic Taylor coefficient of order $k\ge1$ is $$\frac1k\left(\sum_i(s_0+a_i)^{-k}
                  -\sum_i(s_0+b_i)^{-k}\right)\ge0 .$$ Exponentiating $\lambda$ times the logarithm preserves nonnegative coefficients. Analytic convergence of powers on compact subsets follows from positive real parts, proving the result for $H$. If $H$ is nonconstant its first Taylor coefficient is strictly positive. Applying the result at each positive $s_0$ also proves complete monotonicity of $H^\lambda$.

For $t<\pi$ set $R=\tan^2(t/2)$ and $s=\tan^2(\theta/2)$. Expansion of $H_R(s)^\lambda$ around $R$ yields $$(t-\theta)_+^\lambda=\sum_{j\ge0}a_j(R-s)_+^{\lambda+j},
 \qquad a_j\ge0,\quad a_1>0 .$$ At $s=0$ use monotone convergence of the series. For $j\ge1$ the beta identity gives $$(R-s)_+^{\lambda+j}
 =\frac{\int_0^R(R-b)^{j-1}(b-s)_+^\lambda\,db}{\mathrm B(\lambda+1,j)}.$$ Thus the truncated power is a positive mixture of $(b-s)_+^\lambda$ with density positive on $(0,R)$ from the $j=1$ term, plus the $j=0$ atom at $R$. Multiplying by $\lambda+1$ and integrating the angle from $\theta$ to $\pi$ represents $(t-\theta)_+^{\lambda+1}$ as a positive mixture of $G_b$. The mixture value at zero is finite, namely $t^{\lambda+1}$, so Fubini applies to the Gegenbauer coefficients. By the tiny-cap property the coefficient in every fixed degree is strictly positive.

For $t=\pi$, $(\pi-h(s))^\lambda$ is completely monotone and has a Bernstein Laplace measure of finite mass $\pi^\lambda$, with no atom at zero. Each exponential satisfies $$e^{-as}=\frac{a^{\lambda+1}}{\Gamma(\lambda+1)}
          \int_0^\infty e^{-ab}(b-s)_+^\lambda\,db
 \quad(a>0).$$ The same integration now gives a positive mixture of $G_b$ with positive density at all $b>0$, establishing strict positivity. For $\delta>\lambda+1$, positive beta mixing over the cutoff $u\in(0,t)$ of powers $(u-\theta)_+^{\lambda+1}$ yields $(t-\theta)_+^\delta$ and proves the upper range.

# Necessity

For $\delta<\lambda+1$ choose cutoff $t=z/n$ with fixed $z>0$. The uniform Mehler–Heine limit for $0\le u\le1$ is $$P_n(\cos(zu/n))\longrightarrow
 {}_0F_1(; \lambda+1/2;-z^2u^2/4).$$ For instance use the normalized hypergeometric formula with dominated series, since $|(-n)_k(n+2\lambda)_k|/n^{2k}\le(2+2\lambda)^k$ for $k\le n$. Dividing the integral by $C_n^\lambda(1)(z/n)^{2\lambda+\delta+1}$, the limit becomes $$\begin{aligned}
 &\int_0^1(1-u)^\delta u^{2\lambda} {}_0F_1(; \lambda+1/2;-z^2u^2/4)\,du\\
 &\quad=\mathrm B(2\lambda+1,\delta+1)
 {}_1F_2(\lambda+1;\lambda+1+\delta/2,
                       \lambda+3/2+\delta/2;-z^2/4).
\end{aligned}$$ The equality is termwise beta integration and gamma duplication. The hypergeometric result of Cho and Yun (Cho and Yun 2018, Theorem 3.1 and Eq. (3.1)) shows that this last function takes negative values if its parameters $a,b,c$ satisfy $b,c>a>0$ and $b+c<3a+1/2$, because the oscillatory term dominates. Here $b+c-3a-1/2=\delta-\lambda-1<0$. Choose a fixed $z$ with negative limiting value. The original integral is negative at $t=z/n$ for all sufficiently large $n$.

# Scope and credit

The cap covariance construction, product formula, Stieltjes theory and hypergeometric asymptotics are classical. The positive mixture establishes the all-real sufficiency beyond previously known cases, and the necessity reduces to the cited known hypergeometric obstruction. For $\lambda=(d-2)/2$ the spherical threshold in ambient dimension $d\ge3$ is exactly $\delta\ge d/2$.

# AI Usage

An OpenAI Dot research agent developed the cap mixture, real-parameter Stieltjes power proof and hypergeometric reduction. OpenAI Dot prepared the manuscript.

# AI Reviewers

Independent OpenAI Dot mathematical review checked the product identity, cap derivative, positive mixtures, strictness and necessity parameters. No human or formal proof-assistant verification is claimed.





Beatson, R. K., Wolfgang zu Castell, and Yuan Xu. 2014. “A pólya Criterion for (Strict) Positive-Definiteness on the Sphere.” *IMA Journal of Numerical Analysis* 34 (2): 550–68. <https://doi.org/10.1093/imanum/drt008>.





Cho, Yong-Kum, and Hera Yun. 2018. “Newton Diagram of Positivity for 1F2 Generalized Hypergeometric Functions.” *Integral Transforms and Special Functions*, 527–42. <https://doi.org/10.1080/10652469.2018.1464567>.





Cohl, Howard S. 2016. “Report from the Open Problems Session at OPSFA13.” *SIGMA* 12: 071. <https://doi.org/10.3842/SIGMA.2016.071>.





Feng, Han, and Yan Ge. 2022. “Isotropic Positive Definite Functions on Spheres.” *Journal of Functional Analysis* 282 (1): 109287. <https://doi.org/10.1016/j.jfa.2021.109287>.





Xu, Yuan. 2017. “Positive Definite Functions on the Unit Sphere and Integrals of Jacobi Polynomials.” <https://arxiv.org/abs/1701.00787>.




