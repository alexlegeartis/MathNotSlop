# Original question and result

Menshikov and Wade (Menshikov and Wade 2008, sec. 2.3, preprint p. 10), after discussing the simple symmetric walk with random perturbation, ask:

> Another open problem is analysis of the behaviour of this model when $\alpha=1$.

In this case the probability of stepping left from $x\ge1$ is $p_x=1/2+Y_x/x$, clipped to $[\varepsilon,1-\varepsilon]$ where necessary, for bounded iid $Y_x$. Write $q_x=1-p_x$ for the rightward probability. At $0$ the walk holds or jumps to $1$, each with probability $1/2$. This question is about a perturbation of simple symmetric walk, not a perturbation of Sinai’s random environment.



**Theorem 1**. *Set $\kappa=4\mathbb E Y_1$. Almost surely in the environment, the reversible measure $m$ normalized by $m(0)=1$ satisfies $m(x)\sim C_\omega x^{-\kappa}$ for some $C_\omega\in(0,\infty)$. The walk is transient for $\kappa<-1$, null recurrent for $-1\le\kappa\le1$, and positive recurrent for $\kappa>1$. Starting from any fixed site, the following limits are quenched:*

1.  *If $\kappa<1$, $(X_{\lfloor nt\rfloor}/\sqrt n)_{t\ge0}$ converges in Skorokhod law to a Bessel process of dimension $1-\kappa$ started at $0$.*

2.  *If $\kappa=1$, the time-$n$ law tends in total variation to $m$ restricted to $[0,\sqrt n]$ and normalized. In particular, $$\frac{\log(1+X_n)}{\log n}\ \xrightarrow{\mathrm d}\
     \mathrm{Unif}[0,1/2].$$ Starting from $0$, $\Pr_0(X_n=x)/m(x)\sim 2/(C_\omega\log n)$ uniformly on $x\le n^a$ for each $0<a<1/2$.*

3.  *If $\kappa>1$, the time-$n$ law converges in total variation to $m/\sum_xm(x)$.*



# Speed measure and exact drift coordinate

Use conductances $c_x=m(x)q_x$ for the edge from $x$ to $x+1$, so $c_0=1/2$ and $c_x/c_{x-1}=q_x/p_x$. Eventually $$\log(p_x/q_x)=4Y_x/x+O(x^{-3})$$ with a uniform remainder. The centered series $\sum_x(Y_x-\mathbb E Y_1)/x$ converges almost surely by independence and square-summable variances. It follows that $c_x\sim c_* x^{-\kappa}$ with $0<c_*<\infty$ and that $m(x)\sim C_\omega x^{-\kappa}$, with $C_\omega=2c_*$. The one-dimensional hitting quotient gives recurrence exactly when $\sum_x c_x^{-1}=\infty$; in that case finite total $m$ characterizes positive recurrence. The hold at $0$ gives aperiodicity and therefore the positive recurrent limit. Fix a good environment for the rest of the proof.

Define $F(0)=0$ and $$F(x+1)-F(x)=\frac{\sum_{j=0}^x m(j)}{c_x}.$$ Consecutive fluxes cancel to give $(P-I)F=1$, including at $0$. Stopping at $T_R$, the first hit of $R$, gives $\mathbb E_x T_R=F(R)-F(x)$ for $x\le R$. In fact $T_R$ has finite mean on the finite interval (use repeated stretches of $R$ rightward moves), and $F$ is bounded before hitting.

# Bessel scaling below the stationary threshold

Put $d=1-\kappa>0$ and $H=dF$. From the speed asymptotics, $H(x+1)-H(x)\sim2x$ and $H(x)\sim x^2$. The increment $\Delta H$ has conditional mean $d$, variance $V(x)\sim4H(x)$ and absolute bound $K\sqrt{1+H(x)}$. The asymptotic variance follows from the two increments $\pm2x(1+o(1))$ at large $x$; the bounded initial region is absorbed into $K$.

Let $Z_n(t)=H(X_{\lfloor nt\rfloor})/n$. Its drift is $d\lfloor nt\rfloor/n$ and its remainder is a martingale. The submartingale maximal inequality bounds $\Pr(\sup_{t\le T}Z_n(t)>L)$ by $(H(X_0)/n+dT)/L$. Stopped at $Z_n>L$, the conditional martingale variance per step is at most $C_L/n$ and all jumps and the overshoot are $O_L(n^{-1/2})$. The stopping-time second moment estimate thus gives tightness by Aldous’s criterion, with continuous limits.

For smooth compactly supported $f$ the rescaled one-step generator on $z=H(x)/n\le L$ is uniformly $$d f'(z)+2zf''(z)+o(1).$$ Indeed $\mathbb E[(\Delta H)^2\mid x]=V(x)+d^2$, and splitting off finitely many $x$ gives $\sup_{H(x)\le Ln}|V(x)-4H(x)|/n\to0$. The Taylor remainder is $O_L(n^{-1/2})$ after multiplication by $n$. Passing the localized martingale identities to the limit and using compact containment gives the squared-Bessel martingale problem with dimension $d$. It is unique on $[0,\infty)$, also for $0<d<2$ (Revuz and Yor 1999, chap. XI). Since $Z_n(0)\to0$ and $H(x)\sim x^2$, the rescaled walk converges to the square root of that limit.

# Logarithmic critical law

Assume $\kappa=1$ and write $C=C_\omega$. First Poissonize using the rate-one semigroup $P_t=e^{-t(I-P)}$, and set $u_t(x)=P_t(x,0)=P_t(0,x)/m(x)$. By order coupling (independent nearest-neighbor paths until meeting, then identical futures), $u_t(x)\le u_t(0)$. The spectral theorem gives that $u_t(0)$ is nonincreasing, so the strong Markov property at the continuous hitting time $\tau_0$ gives $$u_t(x)\ge u_t(0)\Pr_x(\tau_0\le t).$$ For $0<a<b<1/2$, put $R=\lfloor t^b\rfloor$. The hitting quotient using $c_i^{-1}\sim i/c_*$ bounds $\Pr_x(\tau_R<\tau_0)$ by $K(x/R)^2$ for all $x\le t^a$. Moreover $\mathbb E_x\tau_{\{0,R\}}\le F(R)=O(R^2\log R)$, by the formula for $F$ and mean-one Poisson waits. Thus uniformly for $x\le t^a$, $$\Pr_x(\tau_0>t)\le K\big(t^{2(a-b)}+t^{2b-1}\log t\big)\longrightarrow0.$$ It follows that $u_t(x)/u_t(0)\to1$ uniformly there. Normalization and $\sum_{x\le t^a}m(x)\sim Ca\log t$ imply $\limsup(\log t)u_t(0)\le1/(Ca)$. For the reverse inequality use any $b>1/2$. The discrete one-step drift of $x^2$ is ultimately $1-4Y_x$ and is bounded above everywhere. The second moment from $0$ is $O(1+t)$ both in discrete and Poissonized time. Hence the Poissonized law gives mass $1-o(1)$ to $x\le t^b$. Since $u_t(x)\le u_t(0)$, we obtain $\liminf(\log t)u_t(0)\ge1/(Cb)$. Letting $a$ and $b$ approach $1/2$ proves $u_t(0)\sim 2/(C\log t)$.

Write $\mu_t$ for normalized $m$ on $\{x\le\sqrt t\}$. The density of $\mu_t$ on its support is asymptotic to $2/(C\log t)$. For fixed $a<1/2$, $\mu_t$ and the law from $0$ give mass $2a+o(1)$ to $x\le t^a$ and their densities there agree to relative error $o(1)$. Their total variation distance has limsup at most $1-2a$, so it tends to zero.

To transfer to discrete time, work in $\ell^2(m)$ and put $\phi=\mathbf 1_{\{0\}}$, with projection $\Pi_0$ onto this unit vector. The parity involution $Jf(x)=(-1)^x f(x)$ satisfies $$J(I+P)J=I-P+2P(0,0)\Pi_0.$$ Thus $I+P\ge 2P(0,0)\Pi_0$. With $g=(I+P+\delta I)^{-1}\phi$, this implies $\langle\phi,g\rangle\ge 2P(0,0)|\langle\phi,g\rangle|^2$. If $\nu$ is the spectral measure of $\phi$ for $P$, monotone convergence as $\delta\downarrow0$ yields $\int(1+z)^{-1}\nu(dz)\le[2P(0,0)]^{-1}$. On $[-1,0]$, $(1+z)|z|^{2n}=O(1/n)$ uniformly; on $[0,1]$, $|z^n-e^{-n(1-z)}|=O(1/n)$ uniformly by the expansion of $\log z$ near 1. The negative spectral part of $P_n$ is exponentially small. Consequently $$\|P^n\phi-P_n\phi\|_{\ell^2(m)}=O(n^{-1/2}).$$ These vectors are densities of the two laws from $0$. Their $\ell^1(m)$ difference on $x\le n^b$ is $O(\sqrt{\log n/n})$ for fixed $b>1/2$, and both tails tend to zero by the second moment bound. This proves total variation transfer. Pointwise on $x\le n^a$ the density difference is $O(n^{(a-1)/2})$ since $m(x)\ge c/(1+x)$, giving the near-origin asymptotic as well.

For another fixed start, the first hit of $0$ is almost surely finite. Condition on it being at most a fixed integer, use the result from $0$ and $\|\mu_{n-j}-\mu_n\|_{\mathrm{TV}}\to0$ for fixed $j$, then let the truncation tend to infinity. The logarithmic-uniform law follows from the speed asymptotics restricted at $\sqrt n$.

# Related Work

Lamperti’s small-drift limit theory (Lamperti 1962) is classical. Alexander (Alexander 2011) gives precise local and excursion asymptotics for pointwise Bessel-like drift, including the analogous logarithmic phenomenon at its critical parameter. A genuine iid order-$1/x$ fluctuation is not a pointwise $o(1/x)$ error. Here it is the product of conductance ratios and the resulting exact drift coordinate that absorb those fluctuations. Menshikov and Wade’s preceding classification paper (Menshikov and Wade 2006) does not give these quenched limits at $\alpha=1$.

# AI Usage

OpenAI Dot developed the conductance and drift-coordinate proof, the critical logarithmic argument, and the spectral de-Poissonization, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the exact original model, the Bessel limit, the two logarithmic bounds, and the parity-gauge and total variation arguments.





Alexander, Kenneth S. 2011. “Excursions and Local Limit Theorems for Bessel-Like Random Walks.” *Electronic Journal of Probability* 16: 1–44. <https://doi.org/10.1214/EJP.v16-848>.





Lamperti, John. 1962. “A New Class of Probability Limit Theorems.” *Journal of Mathematics and Mechanics* 11: 749–72.





Menshikov, Mikhail, and Andrew Wade. 2006. “Random Walk in Random Environment with Asymptotically Zero Perturbation.” *Journal of the European Mathematical Society* 8: 491–513. <https://doi.org/10.4171/JEMS/64>.





———. 2008. “Logarithmic Speeds for One-Dimensional Perturbed Random Walks in Random Environments.” *Stochastic Processes and Their Applications* 118: 389–416. <https://doi.org/10.1016/j.spa.2007.04.011>.





Revuz, Daniel, and Marc Yor. 1999. *Continuous Martingales and Brownian Motion*. 3rd ed. Springer.




