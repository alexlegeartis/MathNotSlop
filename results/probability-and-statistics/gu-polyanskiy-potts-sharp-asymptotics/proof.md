# Original questions

Write $q$ for the number of states and $\theta=1/q$. Gu and Polyanskiy [@gp Remark 21 and Section 2.4] conjectured from numerical evidence that the optimizer of their modified log-Sobolev variational expression satisfies $x\log q\to2$, and that for every fixed $p>1$ the sharp constant satisfies $\alpha_p(q)\log q\to1$. The first is Remark 22 in the journal version. We use their established one-heavy-atom reduction (Theorem 1); the variational reduction itself and the exact $p=2$ case are not new (see also [@bt]). We use natural logarithms. The Potts generator is $q/(q-1)$ times unit refresh, so its Dirichlet form has the same factor.

# Modified log-Sobolev inequality

For unit refresh with stationary binary law $(\theta,1-\theta)$, the entropy production divided by the entropy at distribution $(x,1-x)$ is $$R_\theta(x)=\frac{(x-\theta)\log[x(1-\theta)/(\theta(1-x))]}{D(x\|\theta)}
 =1+\frac{D(\theta\|x)}{D(x\|\theta)},$$ where $D$ denotes binary relative entropy. This is the standard variational expression, not a new reduction. For $\theta<1/2$ it has a unique minimum at $x_*>\theta$; for $\theta=1/2$ its infimum is two, in the limit at equilibrium.

To prove this, first consider $x<\theta$. The curvature $h(u)=1/[u(1-u)]$ increases strictly as $u$ moves from $\theta$ leftward. The entropy $D$ is the integral of the curvature with decreasing linear weight, whereas the numerator is the distance times its unweighted integral. Hence $R_\theta(x)>2$. The same argument works in either direction for $\theta=1/2$. For $x>\theta$ let $t=x-\theta$ and use $h(t)=[(\theta+t)(1-\theta-t)]^{-1}$. Set $L(t)=\int_0^t h$, $D(t)=\int_0^t L$. Then $$q_0(t)=\frac{t h'(t)}{h(t)}
       =\frac{\theta}{\theta+t}+\frac{1-\theta}{1-\theta-t}-2.$$ It is strictly convex, with negative initial derivative and derivative tending to infinity. Thus it decreases and then increases strictly. A weighted moving mean $M(t)=\int_0^t wg/\int_0^t w$ of such a function also decreases then increases at most once: writing $A(t)=\int_0^t w$, one has $(A(g-M))'=Ag'$, and $M'$ has the sign of $g-M$. Initially this sign is negative, and after the valley it crosses at most once. Now $r(t)=th(t)/L(t)$ is a weighted moving mean of $1+q_0$ with weight $h$, and $R_\theta=tL/D$ is a weighted moving mean of $1+r$ with weight $L$. Both start by decreasing and tend to infinity at the right endpoint. Thus both have exactly one strict valley, and the unique optimizer satisfies $R_\theta=1+r$. This also gives an exact scalar characterization of the two-state entropy-contraction rate (cf. Chen [@chen p. 152]), multiplied by the sum of its two transition rates.

#### Sparse asymptotics.

Put $\ell=\log(1/\theta)$ and maximize $K(x)=D(x\|\theta)/D(\theta\|x)$ over $x>\theta$. Direct expansion at $x=2/\ell$ gives $$K(2/\ell)=\ell-\log\ell+\log2-2+o(1).$$ Any maximizer tends to zero: for $x\ge\delta>0$, $D(x\|\theta)/x\le\ell+o(\ell)$ and $D(\theta\|x)/x\ge-\log(1-x)/x-o(1)$, uniformly, which bounds $K/\ell$ strictly below one.

Write $L_0=\log(x/\theta)$ and $r_0=\theta/x$. Since $1/u\le h(u)\le1/[(1-x)u]$ for $\theta\le u\le x$, integration gives $$K(x)\le\frac{1}{1-x}\frac{L_0-1+r_0}{1-r_0-r_0L_0}
 \le\frac{L_0+1}{1-x}.$$ The second inequality follows from $e^{-L_0}[(L_0+1)^2+1]\le2$, by differentiation. The trial lower bound therefore entails $L_0\sim\ell$, so $r_0$ is exponentially small. Uniform expansions in this regime yield $$\frac{D(x\|\theta)}x=\ell+\log x-1+O(x+r_0),\quad
 \frac{D(\theta\|x)}x=1+x/2+O(x^2+r_0L_0).$$ In particular $K\le\ell+\log x+C-cx\ell$ for absolute constants $C,c>0$ and small $x$. Comparing with the trial value shows that $-\log(x\ell)+cx\ell$ is bounded above. Thus $k=x\ell$ remains in a compact subinterval of $(0,\infty)$. Uniformly on this subinterval, $$K(x)=\ell-\log\ell+\log k-1-k/2+o(1).$$ The last function of $k$ has its unique maximum at two. Consequently $$x_*\ell\to2,\qquad
 \min R_\theta=1+\frac1\ell+
       \frac{\log\ell+2-\log2}{\ell^2}+o(\ell^{-2}).$$ For the Potts constant multiply by $q/(q-1)$, which does not change this expansion. This proves the first numerical conjecture and the second-order term.

# Every fixed $p>1$

Write $a=\min(1/p,1-1/p)$, so $0<a\le1/2$, $b=a/(1-a)$, and let $m=1$ if $a<1/2$, $m=2$ otherwise. Define $$C=[m(1-a)]^{1/(1-a)}.$$ The sharp result is $$\alpha_p(q)\log q=1-Cq^{-b}+o(q^{-b}),\qquad
 1-x_*\sim Cq^{-b}.$$ Here $x_*$ is any minimizing one-heavy-atom distribution in the established reduction. This is for fixed $p$; no uniform assertion as $p\to1$ is made.

For the binary representation, use $x\ge\theta$, $y=1-x$, and let $u=x/\theta$, $v=y/(1-\theta)$, $r=u/v$. The unit-refresh energy is $$E=\theta(1-\theta)(u^a-v^a)(u^{1-a}-v^{1-a})
   =(x-\theta)F_a(r),\quad
 F_a(r)=\frac{(r^a-1)(r^{1-a}-1)}{r-1}.$$ We optimize $E/[(1-\theta)D(x\|\theta)]$. The quantity $F_a(r)/\log r$ extends positively at $r=1$ with value $a(1-a)$, and $F_a(r)\to1$ at infinity.

Let $\ell=\log q$, and write $$\frac{E}{1-\theta}=x+\frac{\theta y}{1-\theta}-B,\qquad
 \frac{D(x\|\theta)}\ell=x-\frac{H(y)}\ell
              -\frac{y\log(1-\theta)}\ell ,$$ where $H(y)=-y\log y-(1-y)\log(1-y)$ and $$B=\left(\frac{\theta}{1-\theta}\right)^a x^{1-a}y^a+
   \left(\frac{\theta}{1-\theta}\right)^{1-a}x^ay^{1-a}.$$ At $y=k\theta^b$ with fixed positive $k$ the normalized ratio is $$\ell\frac{E}{(1-\theta)D}=1+\theta^b(bk-mk^a)+o(\theta^b).$$ The coefficient has unique minimum at $k=C$, where it equals $-C$. This trial gives a strict improvement over the endpoint ratio one.

To localize every optimizer, use $D(x\|\theta)\le(x-\theta)\log r$. If $r\le q^\eta$ with small fixed $\eta>0$, then for bounded $r$ the normalized ratio diverges, while for sufficiently large $r$ it is at least $1/(2\eta)>1$. Thus $r>q^\eta$. If $x\le1-\delta$, then $B/x=r^{-a}+r^{-(1-a)}=O(q^{-\eta a})$ while $H(y)/(x\ell)\ge-\log x/\ell$ is at least a positive constant divided by $\ell$. The normalized ratio would exceed one, contradicting the trial. Thus $y\to0$.

In this regime $B\sim m\theta^ay^a$, and the positive trial gap of order $\theta^b$ implies $y\ge c'\theta^b$: the improvement is bounded above by $B$ divided by a denominator tending to one. Conversely, if $k=y/\theta^b\to\infty$, the ratio of entropy cost $H(y)/\ell+y\log(1-\theta)/\ell$ to $B$ is asymptotic to a positive constant times $$k^{1-a}\frac{\log(1/y)}{\ell}.$$ This tends to infinity. Indeed, if $k\le e^{b\ell/2}$ the logarithm is at least $b\ell/2$; otherwise $k^{1-a}\ge e^{a\ell/2}$ and $\log(1/y)\to\infty$. The normalized ratio would again exceed one. Hence $k$ lies in a compact positive interval, where the trial expansion is uniform. Its unique minimizing coefficient proves both claimed asymptotics.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the moving-mean characterization, the sparse optimizer localization and both sharp expansions, and drafted the proofs. The established Potts reduction and known $p=2$ case are cited inputs.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot mathematical review checked the exact two primary numerical conjectures, normalization, uniqueness and localization arguments. No formal verification is claimed.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.
