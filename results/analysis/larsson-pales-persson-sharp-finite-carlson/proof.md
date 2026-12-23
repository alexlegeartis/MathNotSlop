# Finite constants

Let $w_j>0$, $\sum_{j=1}^N w_j=1$, $r=\sum_j w_j\alpha_j>0$, and $p=r+1$. For a nonzero nonnegative sequence $(a_k)_{k=1}^m$ write $S_j=\sum_{k\le m} k^{\alpha_j}a_k^p$. Define the best constant $C_m$ in $$\sum_{k\le m} a_k\le C_m\prod_jS_j^{w_j/p}.$$ The equal-weight case includes the multifactor problem of (Larsson, Páles, and Persson 2005, Remark 4); two arbitrary weights cover its two-factor setting.



**Theorem 1**. *For every finite $m$, $$C_m^{p/r}
 =\max_{\lambda_j>0,\ \prod_j\lambda_j^{w_j}=1}
 \sum_{k=1}^m\left(\sum_j w_j\lambda_j k^{\alpha_j}\right)^{-1/r}.$$ An extremizing sequence is proportional to the displayed summand for a maximizing $\lambda$; the factors satisfy $\lambda_j S_j$ independent of $j$.*





*Proof.* The weighted arithmetic–geometric mean identity gives $$\prod S_j^{w_j}=\min_{\prod\lambda_j^{w_j}=1}\sum w_j\lambda_j S_j,$$ with equality at $\lambda_j=(\prod S_i^{w_i})/S_j$. Exchange the two suprema over $a$ and $\lambda$. For fixed $\lambda$, weighted Hölder gives the exact maximum ratio and the asserted sequence. Normalizing $\sum a_k=1$ restricts $a$ to a compact simplex; its denominator is positive, so a maximizer exists and the corresponding $\lambda$ is finite. This also proves attainment. ◻



For two factors with $\alpha_1<r<\alpha_2$ and $\theta=w_1$, set $\lambda_j=R^{r-\alpha_j}$. All feasible $\lambda$ have this form. Put $$\phi(t)=(\theta t^{\alpha_1}+(1-\theta)t^{\alpha_2})^{-1/r}.$$ Then $C_m^{p/r}=\max_{R>0}R^{-1}\sum_{k\le m}\phi(k/R)$. The same AM–GM/Hölder proof works for integration over any bounded positive interval, replacing the power sum by the integral. Classical resolvent optimizations, including the quadratic case, are antecedents (Ilyin et al. 2015); the following sharp limiting gap is our additional result.

# Unique continuum shape and asymptotic gap

Assume $\alpha_{\min}\ge0$ and $\alpha_{\min}<r<\alpha_{\max}$. Write $b_j=\alpha_j-r$. Parameterize $\log\lambda_j=\ell_j-b_j\log R$, with $\sum_jw_j\ell_j=0$ and $\ell\perp b$ in Euclidean coordinates. This is a unique gauge. Define $$\phi_\ell(t)=\Big(\sum_j w_j e^{\ell_j}t^{\alpha_j}\Big)^{-1/r},\quad
 I(\ell)=\int_0^\infty\phi_\ell(t)\,dt .$$ Then the finite objective is $Z_m(\ell,R)=R^{-1}\sum_{k\le m}\phi_\ell(k/R)$. In logarithmic integration coordinates $I(\ell)=\int_{\mathbb R}(\sum w_j e^{\ell_j+b_j x})^{-1/r}\,dx$.



**Theorem 2**. *There is a unique continuum maximizing gauge $\ell_*$. Put $u=\alpha_{\min}/r$, $v=\alpha_{\max}/r$, $a=1-u$, $b=v-1$, and $$K=-\zeta(u)\Big(\sum_{\alpha_j=\alpha_{\min}}w_j e^{\ell_{*,j}}\Big)^{-1/r},
 \quad L=\frac{\big(\sum_{\alpha_j=\alpha_{\max}}w_j e^{\ell_{*,j}}\big)^{-1/r}}{b}.$$ Here $-\zeta(0)=1/2$. With $c=(aK/(bL))^{1/(a+b)}$, $$C_\infty^{p/r}-C_m^{p/r}\sim (Kc^{-a}+Lc^b)m^{-ab/(a+b)}.$$ Every maximizing shape and scale satisfies $\ell_m\to\ell_*$ and $R_m\sim c\,m^{b/(a+b)}$, and $C_\infty^{p/r}=I(\ell_*)$.*



#### Continuum optimization.

On the weighted-mean-zero hyperplane, $\max_j z_j\ge c_w\|z\|$. Since $\ell\perp b$, this implies $$I(\ell)\le C\int e^{-c'(\|\ell\|+|x|)}\,dx,$$ so a maximum exists. The logarithmic integrand $f_\ell(x)$ is strictly log-concave as a function of $\ell+bx$ on that hyperplane. For two distinct gauges $\ell,\ell'$, normalize the integrands to densities $p,p'$. Let $T$ be their increasing quantile transport, so $T'=p(x)/p'(T(x))>0$. With $\eta\in(0,1)$, the map $z=(1-\eta)x+\eta T(x)$ is an increasing bijection. Strict log-concavity gives $$f_{(1-\eta)\ell+\eta\ell'}(z)>f_\ell(x)^{1-\eta} f_{\ell'}(T(x))^\eta,$$ since the difference $\ell'-\ell$ cannot be a multiple of $b$. Combining $z'\ge (T')^\eta$ and change of variables proves strict log-concavity of $I$ on the gauge space, hence uniqueness. Each $\phi_\ell$ is decreasing, and its right-endpoint Riemann sum is bounded by its integral and approaches it as $R\to\infty$. Taking finite cutoffs to infinity proves the formula for $C_\infty$.

#### Discretization loss.

Put $$\begin{aligned}D_R(\ell)&=I(\ell)-R^{-1}\sum_{k\ge1}\phi_\ell(k/R),\\ T_m(\ell,R)&=R^{-1}\sum_{k>m}\phi_\ell(k/R).\end{aligned}$$ Both are positive. For a fixed shape, as $R\to\infty$, $$D_R(\ell)\sim K(\ell)R^{-a},\qquad
 T_m(\ell,R)\sim L(\ell)(R/m)^b
 \quad(m/R\to\infty),$$ where $K(\ell),L(\ell)$ are the preceding formulas with $\ell$ in place of $\ell_*$. To see the first assertion for $0<u<1$, use the cellwise identity $$R^aD_R=\sum_{k\ge1}\int_{k-1}^k
 R^{-u}[\phi_\ell(z/R)-\phi_\ell(k/R)]\,dz.$$ By differentiation, $-\phi'_\ell(t)\le C t^{-u-1}$, uniformly on compact shapes. The first cell is dominated by a multiple of $z^{-u}$ and the remaining cells by $C(k-1)^{-u-1}$. Dominated convergence gives the small-$t$ coefficient times $$\sum_{k\ge1}\left[\int_{k-1}^k z^{-u}\,dz-k^{-u}\right]=-\zeta(u)>0 .$$ For $u=0$, integration by parts cellwise gives $RD_R=\int_0^\infty\{Rt\}(-\phi'_\ell(t))dt$. Fractional parts weakly average to $1/2$ against every integrable function, by step-function approximation, so $RD_R\to\phi_\ell(0)/2$. Along $\ell\to\ell_*$ this averaging remains valid: the nonnegative derivatives converge pointwise with convergent integrals $\phi_\ell(0)$, hence in $L^1$. The tail estimate follows by bounding the decreasing sum between integrals from $(m+1)/R$ and $m/R$ and using $\phi_\ell(t)\sim bL(\ell)t^{-v}$ uniformly on compact shapes.

#### Optimal scale.

Choosing the fixed shape $\ell_*$ and $R=c m^{b/(a+b)}$ proves an upper bound of order $m^{-ab/(a+b)}$ on the gap. For a maximizing pair $\ell_m,R_m$, the decomposition $$I(\ell_*)-Z_m=(I(\ell_*)-I(\ell_m))+D_{R_m}(\ell_m)+T_m(\ell_m,R_m)$$ has three nonnegative terms. Coercivity and uniqueness give $\ell_m\to\ell_*$. Necessarily $R_m\to\infty$ (on compact positive $R$ the discretization loss is bounded away from zero; at $R\downarrow0$ the whole sum tends to zero by the tail power bound), and $m/R_m\to\infty$ (otherwise the tail integral stays positive). The preceding asymptotics then force $R_m/m^{b/(a+b)}$ into a compact positive interval. The scaled gap is bounded below by the minimum of $Kt^{-a}+Lt^b$; its unique minimizer is $c$, and the fixed-shape construction attains the leading bound. This proves the theorem and the scale convergence. If all exponents are equal to $r$, AM–GM gives the elementary exact harmonic-number constant $C_m=(\sum_{k\le m}1/k)^{r/p}$.

For the classical Carlson inequality the two exponents are $0,2$, $r=1$ and $\theta=1/2$, so $\phi(t)=2/(1+t^2)$, $I=\pi$, $K=1$, $L=2$. Consequently $$C_m^2=\pi-2\sqrt{2}\,m^{-1/2}+o(m^{-1/2}),
 \qquad R_m\sim\sqrt{m/2}.$$

# Mixed powers

For $p,q>1$, $\lambda,\mu>0$, define $$S=\sum_{k\le m}k^{p-1-\lambda}a_k^p,\quad
 T=\sum_{k\le m}k^{q-1+\mu}a_k^q,\quad
 s=\frac{\mu}{p\mu+q\lambda},\quad t=\frac{\lambda}{p\mu+q\lambda}.$$ Let $C_m$ be the sharp constant in $\sum a_k\le C_m S^sT^t$, the inequality in (Larsson, Páles, and Persson 2005, Remark 5, Eq. (17)). Set $A_k=k^{p-1-\lambda}$, $B_k=k^{q-1+\mu}$ and $\eta=s/(s+t)$. The AM–GM identity on $\sum a_k=1$ now yields $$C_m^{-1/(s+t)}
 =\min_{\tau>0}\min_{\substack{a_k\ge0\\\sum a_k=1}}
 \big[\eta\tau S+(1-\eta)\tau^{-\eta/(1-\eta)}T\big].$$ The inner strictly convex problem has positive optimizing coordinates and is solved by one multiplier $\ell$: $$p\eta\tau A_k a_k^{p-1}
 +q(1-\eta)\tau^{-\eta/(1-\eta)} B_k a_k^{q-1}=\ell.$$ Each coordinate is a strictly increasing scalar function of $\ell$; normalize the sum to one. The outer minimizer exists since $S$ and $T$ have positive lower bounds on the simplex.

The infinite sharp constant is finite, by Hölder splitting at $N$: the head is at most $C S^{1/p}N^{\lambda/p}$, the tail at most $C T^{1/q} N^{-\mu/q}$, with balance $N=(T^{1/q}/S^{1/p})^{1/(\lambda/p+\mu/q)}$ when this is at least one; otherwise the full tail estimate suffices. Let $$S_{\min}=\left(\sum_{k\le m}A_k^{-1/(p-1)}\right)^{1-p},
 \qquad T_{\min}=\left(\sum_{k\le m}B_k^{-1/(q-1)}\right)^{1-q}.$$ These are positive lower bounds on the normalized simplex. Choose $$e=\min\left(1,
 (S_{\min}/(8s A_{m+1}))^{1/(p-1)},
 (T_{\min}/(8t B_{m+1}))^{1/(q-1)}\right)>0 .$$ Append $e$ to a normalized finite extremizer. The denominator’s logarithmic increase is at most $e/4$, since $\log(1+y)\le y$; the numerator’s logarithmic increase $\log(1+e)\ge e/2$. Hence $$C_m\le C_\infty\exp(-e/4)<C_\infty .$$ This proves the strict improvement asked in Remark 5 in the usual Levin finite-series regime and gives an explicit finite gap without requiring an analytic value of the infinite constant. If both signed parameters are negative, swapping the two factors converts to the positive-parameter case.

# AI Usage

An OpenAI Dot research agent developed the exact finite optimization, sharp discretization and tail asymptotic, continuum shape uniqueness, and mixed-power improvement. OpenAI Dot prepared the manuscript.

# AI Reviewers

An independent OpenAI Dot mathematical review checked the weighted AM–GM/Hölder reduction, compactness and uniqueness arguments, asymptotic estimates, and strict mixed-power improvement. No human or proof-assistant review is claimed.





Ilyin, Alexei, Ari Laptev, Michael Loss, and Sergey Zelik. 2015. “One-Dimensional Interpolation Inequalities, Carlson–Landau Inequalities and Magnetic Schrödinger Operators.” <https://arxiv.org/abs/1502.01572>.





Larsson, Leo, Zsolt Páles, and Lars-Erik Persson. 2005. “Carlson Type Inequalities for Finite Sums and Integrals on Bounded Intervals.” *Bulletin of the Australian Mathematical Society* 71: 275–84. <https://doi.org/10.1017/S0004972700038247>.




