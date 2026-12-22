# Original question

For a continuous-time reversible chain, Aldous asked whether a rare hitting time is approximately independent of its stationary starting state (Aldous 2010, slide 9).

> “In the setting of (\*\*) give a bound on the dependence between initial state $X_0$ and $\tau_A$, for instance” $$\max_{f,h}\operatorname{cor}_\pi(f(X_0),h(\tau_A))
>  \le \psi\!\left(t_{\mathrm{rel}}/\mathbb E_\pi\tau_A\right).$$ *[Aldous, Open Problem 2, slide 9 (January 2010)](https://www.stat.berkeley.edu/~aldous/Talks/MChitting.pdf#page=9)*

Here (\*\*) is a bound on the error in the *marginal* exponential approximation. The distinction between joint dependence and maximal correlation matters for the question above.

# Result and proof

Let $X$ be an irreducible reversible continuous-time Markov chain on a finite state space with stationary law $\pi$. Take a nonempty proper target $A$, let $\tau=\tau_A$, and define $m=\mathbb E_\pi\tau$, $r=t_{\mathrm{rel}}/m$. All joint probabilities below use a stationary start unless indicated otherwise. Write $\mu_x$ for the conditional law of $\tau$ given $X_0=x$ and $\bar\mu=\sum_x\pi_x\mu_x$. Put $$\begin{aligned}
 \alpha&=\sup_{F,H}
       \big|\mathbb P(X_0\in F,\tau\in H)-\pi(F)\bar\mu(H)\big|,\\
 \beta&=\mathbb E_\pi d_{\mathrm{TV}}(\mu_{X_0},\bar\mu).
\end{aligned}$$ The supremum is over starting-state events $F$ and Borel time events $H$.



**Theorem 1**. *For a universal $C$ and $0<r\le1$, $\alpha\le\beta\le C r\log(e/r)$. There are chains with $r\to0$ and $\alpha\ge c r\log(1/r)$ for a fixed $c>0$. For every measurable $0\le h\le1$, $$\left\|\mathbb E_\pi[h(\tau)\mid X_0]-\mathbb E_\pi h(\tau)\right\|_{L^2(\pi)}
 \le \sqrt r.$$ The constant $1$ is asymptotically sharp as $r\to0$. There is no vanishing maximal-correlation bound, even for initial law $\pi(\,\cdot\mid A^c)$.*



#### The killed spectral expansion.

Let $K$ be the negative generator killed on $A$, in the $L^2(\pi)$ subspace of functions zero on $A$. It is self-adjoint and strictly positive by the Dirichlet form. Let $(\lambda_i,\varphi_i)$ be its eigenpairs in increasing order with an orthonormal eigenbasis. Write $a_i=\langle1,\varphi_i\rangle_\pi$. Then $$g_t(x):=\mathbb P_x(\tau>t)=\sum_i a_i e^{-\lambda_i t}\varphi_i(x),
 \qquad
 m=\sum_i\frac{a_i^2}{\lambda_i}\le\frac{1}{\lambda_1}.$$ All eigenfunctions are extended by zero on $A$. Poincaré applied to $\varphi_1$ gives $1-a_1^2\le t_{\mathrm{rel}}\lambda_1\le r$. If there is a second killed eigenvalue, then $\lambda_2\ge 1/t_{\mathrm{rel}}$ by min–max: every two-dimensional subspace of functions vanishing on $A$ contains a mean-zero vector.

#### Upper bound in absolute regularity.

It is enough to take $r\le e^{-2}$. Set $s=t_{\mathrm{rel}}\log(1/r)$ and $u=a_1\varphi_1$. Write $g_s=e^{-\lambda_1s}u+R_s$; the bound on the higher eigenvalues gives $\|R_s\|_2\le r^{3/2}$. Since $0\le g_s\le1$ and $\mathbb E_\pi u=a_1^2$, $$\begin{aligned}
 \mathbb E_\pi(u-1)_+&\le e^{\lambda_1s}-1
                         +e^{\lambda_1s}r^{3/2},\\
 \mathbb E_\pi|u-1|&=2\mathbb E_\pi(u-1)_++1-a_1^2
                         =O(r\log(1/r)).
\end{aligned}$$ The last step uses $\lambda_1s\le r\log(1/r)$.

Compare each $\mu_x$ to $\nu=\operatorname{Exp}(\lambda_1)$. On $[0,s]$, the expected variation of their difference is at most $\mathbb P_\pi(\tau\le s)+1-e^{-\lambda_1s}\le r+2\lambda_1s$. Indeed the unconditional survival is at least $a_1^2e^{-\lambda_1s}$. On $(s,\infty)$, differentiation of the survival formula gives the density difference $$(u(x)-1)\lambda_1e^{-\lambda_1 t}
   +\sum_{i\ge2} a_i\lambda_i e^{-\lambda_i t}\varphi_i(x).$$ The first term integrates in expected absolute value to at most $\mathbb E_\pi|u-1|$. At $t\ge s\ge t_{\mathrm{rel}}$, $\lambda e^{-\lambda t}$ decreases for $\lambda\ge 1/t_{\mathrm{rel}}$. The second term has $L^1(\pi)$ norm bounded by its $L^2(\pi)$ norm, at most $\sqrt r\,t_{\mathrm{rel}}^{-1}e^{-t/t_{\mathrm{rel}}}$, with integral at most $r^{3/2}$. Empty higher-mode sums cause no problem. Thus $\mathbb E_\pi d_{\mathrm{TV}}(\mu_{X_0},\nu)=O(r\log(1/r))$. Convexity bounds $d_{\mathrm{TV}}(\bar\mu,\nu)$ by the same expectation, and the triangle inequality proves the result for $\beta$. For any two events their dependence is $\left|\mathbb E_\pi[1_F(X_0)(\mu_{X_0}(H)-\bar\mu(H))]\right|\le\beta$.

#### Matching lower bound using two events.

On $\{0,\dots,N\}$, take reflected birth–death rates $1$ to the right and $2$ to the left, and target $N$. Then $\pi_i\propto2^{-i}$ and $t_{\mathrm{rel}}\asymp1$. For the upper relaxation bound, write $\Delta_j=f(j)-f(j-1)$ and apply Cauchy–Schwarz to $\sum_{j\le i}\Delta_j$ with weights $2^{j/2}$. After summing in $i$ with weights $\pi_i$, the total bound is $C\sum_j2^{-j}\Delta_j^2$, a constant times the Dirichlet form. For the lower relaxation bound, all eigenvalues of the negative generator are at most twice the maximum exit rate $3$. If $m_i=\mathbb E_i\tau_N$ and $d_i=m_i-m_{i+1}$, the hitting equations give $d_0=1$ and $d_i-2d_{i-1}=1$. Thus $m_0=2^{N+1}-N-2$, and since $\pi_0$ is bounded below and $m_i\le m_0$, $r\asymp2^{-N}$.

Let $F=\{\lceil N/2\rceil\le X_0\le N-1\}$ and $H=\{\tau_N\le2N\}$. The probability $h_i$ of hitting $N$ before $0$ from $i$ is $(2^i-1)/(2^N-1)$. Conditioned on this success, the up and down rates are $h_{i+1}/h_i>2$ and $2h_{i-1}/h_i<1$. Dynkin’s formula stopped at $N$ gives mean remaining time at most $N-i$, because the drift is at least one. Thus $\mathbb P_i(H)\ge h_i/2$, and $\mathbb P(F\cap H)\ge cN2^{-N}$ because $\pi_i h_i\ge c'2^{-N}$ at each of the indicated sites. By stationarity the expected number of jumps $N-1\to N$ before $2N$ is $2N\pi_{N-1}$, so $\mathbb P(H)\le\pi_N+2N\pi_{N-1}=O(N2^{-N})$. Since $\mathbb P(F)=O(2^{-N/2})$, the independent product is negligible. This proves $\alpha\ge c r\log(1/r)$ along this family.

#### The sharp bounded-test $L^2$ estimate.

For measurable $h$ valued in $[0,1]$, put $b_i=\int_0^\infty h(t)\lambda_i e^{-\lambda_i t}\,dt$. If $v(x)=\mathbb E_x h(\tau)$, the survival expansion gives $v=h(0)1_A+\sum_i a_i b_i\varphi_i$, with all $b_i$ in $[0,1]$. Hence $$\|v-\mathbb E_\pi v\|_2^2
 \le\|v-b_1\|_2^2
 =\pi(A)(h(0)-b_1)^2+\sum_{i\ge2}a_i^2(b_i-b_1)^2
 \le 1-a_1^2\le r .$$

#### Sharpness and failure of maximal correlation.

Take three states $a-b-c$, target $a$, with rates $q_{ab}=q_{ba}=1$, $q_{bc}=\varepsilon$, $q_{cb}=\varepsilon^2$. Then $\pi=(\varepsilon,\varepsilon,1)/(1+2\varepsilon)$. The two positive eigenvalues sum to $2+\varepsilon+\varepsilon^2$ and have product $\varepsilon(1+2\varepsilon)$; hence $t_{\mathrm{rel}}\sim2/\varepsilon$. The mean hitting times at $b,c$ are $1+\varepsilon^{-1}$ and $1+\varepsilon^{-1}+\varepsilon^{-2}$, so $m\sim\varepsilon^{-2}$ and $r\sim2\varepsilon$.

For $h(t)=1_{\{t\le\log(1/\varepsilon)\}}$, its conditional mean is $1$ at $a$, at least $1-2\varepsilon$ at $b$ by using the first jump, and at most $\varepsilon^2\log(1/\varepsilon)$ at $c$ by requiring a jump. Thus $\|v-1_{\{a,b\}}\|_2=O(\varepsilon^{3/2})$ and $\|v-\mathbb E_\pi v\|_2\sim\sqrt{2\varepsilon}\sim\sqrt r$.

The event $\tau=0$ already gives correlation one from stationarity. Even excluding it, under $\pi(\,\cdot\mid A^c)$, the indicators $1_{\{X_0=b\}}$ and $h(\tau)$ each have mean asymptotic to $\varepsilon$ and differ with probability $O(\varepsilon^2\log(1/\varepsilon))=o(\varepsilon)$. Their correlation tends to one. The ratio $r$ still tends to zero if its mean is taken under this conditional initial law.

# Related Work

The stationary marginal exponential approximation is classical; see Aldous and Fill (Aldous and Fill 2002, Proposition 3.23). The killed spectral representation and the Poincaré inequality used here are standard. The bounds above concern the joint law of the starting state and the hitting time. They identify different sharp rates for event dependence and bounded-test conditional means.

# AI Usage

OpenAI Dot derived the killed-spectrum bounds, designed the two birth–death examples, and checked the original question and the distinction between dependence metrics.

# AI Reviewers

A separate OpenAI research agent checked the source question, the killed-chain expansion and spectral estimates, and the sharpness and correlation examples.





Aldous, David. 2010. “Mixing Times and Hitting Times.” <https://www.stat.berkeley.edu/~aldous/Talks/MChitting.pdf>.





Aldous, David, and James Allen Fill. 2002. “Reversible Markov Chains and Random Walks on Graphs.” <https://www.stat.berkeley.edu/~aldous/RWG/book.pdf>.




