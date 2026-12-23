# Original question

Each site of $\mathbb Z$ holds a permanent cookie with probability $p$, independently; write $q=1-p$. Starting with one particle at the origin, at each step every particle makes a simple symmetric walk step, then produces one child at a cookie or zero or two children with equal probabilities at a site without a cookie. Let $m_n$ be the probability that generation $n$ is nonempty, averaged also over the environment. Conjecture 6.1 of Engländer and Sieben (Engländer and Sieben 2011, sec. 6.2) asks whether $m_n=2/(qn)+f(n)$ with $n^{3/2}f(n)\to C(p)>0$.



**Theorem 1**. *For every fixed $0<p<1$, $$m_n=\frac{2}{qn}
    +\frac{16p(5-2\sqrt2)}{3q^2\sqrt{2\pi}}\frac{1}{n^{3/2}}
    +o(n^{-3/2}).$$*



The endpoints have different interpretations: at $p=0$ the ordinary binary Galton–Watson law has no $n^{-3/2}$ term, and at $p=1$ survival is certain.

# Uniform quenched survival

Let $\xi_y$ indicate an active (cookie-free) site, let $P$ denote simple-walk averaging, and write $u_t^\xi(x)$ for the quenched survival probability. The offspring generating functions give $$\label{eq:u}
 u_0^\xi=1,\qquad
 u_{t+1}^\xi=P\big(u_t^\xi-\xi (u_t^\xi)^2/2\big).$$ The local maps increase in $u\in[0,1]$; hence changing a site from a cookie to an active site only decreases $u_t^\xi$.

We use the following uniform estimate, with $b=1/16$ and $M=\lfloor n^{1/8}\rfloor$. Except on an event of probability at most $C e^{-c n^\delta}$ in the environment, for some $c,C,\delta>0$ depending only on $p$, $$\label{eq:first}
 u_t^\xi(x)=\frac{2}{qt}\big(1+O(t^{-b})\big)
           \qquad (M\le t\le n,\ |x|\le n).$$ The same assertion holds with either prescribed value at any one specified site, because its conditional law has density at most $1/\min(p,q)$ relative to the original environment. This density bound also applies when an independent walk is included.

To prove the uniform quenched estimate, for an independent simple walk $S$ put $A_t=\sum_{i=1}^t \xi_{S_i}$. On a walk segment of length $r$, all centered prefixes are bounded in absolute value by $r^{1-b}$, except on an event of joint probability at most $C e^{-c r^\delta}$. Indeed, writing $L_r(z)$ for occupation counts, $\max_z L_r(z)\le r^{5/8}$ with such a probability bound: after the first visit to a site, consecutive return times are independent, each exceeding $r$ with probability at least $c/\sqrt r$. This last inequality follows from the one-dimensional return probability $\Pr(\tau_0^+>2j)=4^{-j}\binom{2j}{j}$. Sum the resulting geometric bound over the reachable sites. Given the walk, each scenery sum is a weighted sum of independent Bernoulli variables with sum of squared weights at most $r\max_z L_r(z)$. Hoeffding’s inequality and a union bound over the $r$ prefixes now give the stretched-exponential estimate. It is uniform in the starting point of the segment.

Compress the branching genealogy by suppressing the neutral steps. A one-dimensional walk reaches a fixed active site almost surely whenever such a site exists, which occurs for almost every environment. The compressed genealogy is therefore the ordinary critical binary Galton–Watson tree. If $s_j$ denotes its generation-$j$ survival probability, then $s_{j+1}=s_j-s_j^2/2$, and the reciprocal recursion gives $s_j=2/j+O(\log(j)/j^2)$. In detail, $s_j\le 2/(j+2)$ and $s_{j+1}^{-1}-s_j^{-1}=1/2+O(s_j)$. For every $j$, $$s_j-\Pr_x^\xi(A_t\ge j)
 \ \le\ u_t^\xi(x)\
 \le\ s_j+\Pr_x^\xi(A_t<j).$$ For the upper bound, if the actual process survives but compressed generation $j$ is empty, some terminal particle has fewer than $j$ active encounters. The expected number of these particles is $\Pr_x^\xi(A_t<j)$ by the mean-one branching rule. For the lower bound, if the compressed generation exists but the actual process is extinct at $t$, that generation has a particle born by $t$. The expected number of its particles born by $t$ equals $\Pr_x^\xi(A_t\ge j)$: from each such birth the expected number of terminal descendants is one, and their descendant sets partition the terminal particles with at least $j$ active encounters. This uses only birth times up to $t$. Choose integers just outside $qt\pm 2t^{1-b}$ in the two bounds. The annealed deviation estimate and Markov’s inequality give stretched-exponentially small quenched deviations outside an exceptional set of the same kind. A union bound over $(t,x)$ proves the uniform quenched estimate. In particular $m_n\sim 2/(qn)$.

# Influence of one site

For a fixed $y$, couple environments $\xi^-,\xi^+$ by keeping all other sites the same and setting $\xi_y^-=0$, $\xi_y^+=1$. Write $D_n(y)=u_n^-(0)-u_n^+(0)$. Subtracting the survival recurrence and unrolling the resulting linear recurrence yields $$\label{eq:infl}
 D_n(y)=\sum_{k=0}^{n-1}\mathbb E_S\left[
 \mathbf{1}_{\{S_{n-k}=y\}}\frac{u_k^+(y)^2}{2}
 \prod_{i=1}^{n-k-1} B_{n-i}(S_i)\right],
 \qquad
 B_t=1-\frac{\xi^-(u_t^-+u_t^+)}{2}.$$ Here the expectation is over the walk alone and $0\le B_t\le 1$.

On a joint walk/environment event of complement probability $C e^{-c n^\delta}$, uniformly in $k\ge M$, the product in the influence identity is $$\label{eq:product}
 \big(k/n\big)^2\big(1+O(M^{-b})\big).$$ Indeed, by the uniform quenched estimate the log of a factor at $t=n-i$ is $-2\xi^-(S_i)/(qt)+O(t^{-1-b}+t^{-2})$. To replace $\xi^-(S_i)$ by $q$, group the decreasing $t$ into blocks $[r,2r)$, $r=2^jM$. Each is a walk segment of length at most $r$; the prefix estimate holds for all the blocks by a union bound and the single-site conditional density bound. Summation by parts bounds any truncated block’s centered sum weighted by $1/t$ by $O(r^{-b})$. Summing these bounds and using $\sum_{t=k+1}^{n-1}t^{-1}=\log(n/k)+O(1/k)$ proves the attenuation estimate. For $k<M$, retain only factors with $t\ge M$ and bound the others by one, obtaining the upper bound $C(M/n)^2$. Bounds here and below are uniform in the specified site $y$, without conditioning the walk on its endpoint.

Put $p_j(y)=\Pr_0(S_j=y)$ and $K_n(y)=\sum_{j=1}^n p_j(y)$. On the joint good event and for $k\ge M$, the squared survival factor times the product in the influence identity is $2(qn)^{-2}(1+O(M^{-b}))$. For $k<M$ it is at most $CM^2n^{-2}$. The bad event contributes an $L^2$ error bounded by $Cn$ times the square root of its probability, by conditional Jensen and the summands’ boundedness. Thus $$\begin{aligned}
 \left\|D_n(y)-\frac{2K_n(y)}{q^2n^2}\right\|_2
 &\le C M^{-b}n^{-2}K_n(y)
       +CM^2n^{-2}\sum_{j=n-M+1}^{n}p_j(y)
       +Ce^{-c n^\delta}. \label{eq:err}
\end{aligned}$$ Both quantities on the left vanish for $|y|>n$. Because $\|p_j\|_{\ell^2}^2=p_{2j}(0)=O(j^{-1/2})$, the $\ell^2$ norm over $y$ of the right side of the influence estimate on $[-n,n]$ is $o(n^{-5/4})$. The middle term has norm $O(M^3n^{-9/4})$. At $y=0$ the error is $o(n^{-3/2})$, using $p_j(0)=O(j^{-1/2})$ and $K_n(0)=O(\sqrt n)$.

# The annealed correction

The centered residual $$R_n=u_n^\xi(0)-m_n+
           \frac{2}{q^2 n^2}\sum_yK_n(y)(\xi_y-q)$$ has $L^2$ norm $o(n^{-5/4})$ by Efron–Stein on the site coordinates: its two-state difference at $y$ is precisely $2K_n(y)/(q^2n^2)-D_n(y)$. Bernoulli independence implies $$\operatorname{Var}(u_n^\xi(0))
   =\frac{4p}{q^3}\kappa_2 n^{-5/2}+o(n^{-5/2}),\qquad
 \kappa_2=\frac{8(\sqrt2-1)}{3\sqrt{2\pi}} .$$ Indeed $\sum_y K_n(y)^2=\sum_{i,j=1}^n p_{i+j}(0)$. Stirling’s formula gives zero at odd times and $p_l(0)\sim \sqrt{2/\pi}\,l^{-1/2}$ at even times. The normalized double sum tends to $(2\pi)^{-1/2}\int_0^1\int_0^1 (s+t)^{-1/2}\,ds\,dt=\kappa_2$: the even sublattice has density one half and the sum over $i+j\le\varepsilon n$ is $O((\varepsilon n)^{3/2})$. Similarly $K_n(0)\sim\kappa_1\sqrt n$ with $\kappa_1=2/\sqrt{2\pi}$.

There is also a local covariance. Averaging the two values of $\xi_0$ gives, exactly, $$\mathbb E[(\xi_0-q)u_n^\xi(0)^2]
       =-pq\,\mathbb E[D_n(0)(u_n^+(0)+u_n^-(0))].$$ The forced values sum to $4/(qn)(1+O(n^{-b}))$ off the stretched-exponentially small exceptional set; all variables here are bounded on that set. By the influence estimate at $y=0$ the last expression is $-(8p/q^2)\kappa_1 n^{-5/2}+o(n^{-5/2})$. Taking expectations in the survival recurrence, using stationarity of the environment, therefore gives $$m_{n+1}=m_n-\frac q2 m_n^2+H n^{-5/2}+o(n^{-5/2}),
 \qquad H=\frac{p}{q^2}(4\kappa_1-2\kappa_2).$$ Put $z_n=n^{3/2}(m_n-2/(qn))$. The comparison sequence $2/(qn)$ has a residual $O(n^{-3})$ in the quadratic recursion. Since $m_n\sim 2/(qn)$, subtraction and rescaling give $$z_{n+1}=\left(1-\frac{1/2+o(1)}{n}\right)z_n
               +\frac{H+o(1)}{n}.$$ Center at $2H$ and iterate the inequality with multiplier at most $1-c/n$ and additive error $\varepsilon/n$ for all sufficiently large $n$. The limit superior of the absolute centered sequence is at most $\varepsilon/c$; let $\varepsilon\downarrow0$. This gives the stated coefficient.

# Related Work

Engländer and Peres (Engländer and Peres 2017) proved the first-order quenched asymptotic for the model. Chen, Gu and Zhao (Chen, Gu, and Zhao 2026, Eq. (1.5)) restate the one-dimensional second-order conjecture in their study of first-order and Yaglom laws; their notation uses $p$ for the active-site probability. The present note evaluates the second-order annealed term, not the quenched correction or a conditional population limit law.

# AI Usage

OpenAI Dot developed the compressed-genealogy estimate and the one-site attenuation argument. It used the spatial influence profile to compute the variance and site covariance, and derived the final scalar asymptotic and its coefficient.

# AI Reviewers

A separate OpenAI review verified the original conjecture and the 2026 restatement, the compressed genealogy and conditioning estimates, the product approximation and influence error, and the two covariance constants and their combination.





Chen, Xinxin, Chenlin Gu, and Zhiqi Zhao. 2026. “Branching Random Walk in Random Environment.” arXiv:2608.13084. <https://arxiv.org/abs/2608.13084>.





Engländer, János, and Yuval Peres. 2017. “Survival Asymptotics for Branching Random Walks in IID Environments.” arXiv:1703.09731. <https://arxiv.org/abs/1703.09731>.





Engländer, János, and Nándor Sieben. 2011. “Critical Branching Random Walk in an IID Environment.” *Monte Carlo Methods and Applications* 17 (2): 169–93. <https://doi.org/10.1515/MCMA.2011.008>.




