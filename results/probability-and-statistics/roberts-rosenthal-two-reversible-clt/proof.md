# Original question

Roberts and Rosenthal ask whether geometric ergodicity and a square-integrable observable imply a central limit theorem at the usual square-root scale. They single out

> “chains of the form $P=P_1P_2$, where each of $P_1$ and $P_2$ is reversible with respect to $\pi(\cdot)$, but $P$ is not reversible” *Roberts and Rosenthal, paragraph after preprint Open Problem 3, [§5.2, p. 38](https://arxiv.org/pdf/math/0404033v1#page=38) (Roberts and Rosenthal 2004a)*

Without the product constraint the answer was already negative. The published survey (Roberts and Rosenthal 2004b, Theorem 26) reports Häggström’s counterexample (Häggström 2005), whose follow-up (Häggström 2006) credits Bradley’s earlier construction (Bradley 1983, Theorem 2).

# A product with strictly positive factors



**Theorem 1**. *There are two reversible kernels with strictly positive entries on a countable state space, sharing an invariant distribution $\pi$, such that their product is geometrically ergodic but the $\sqrt n$-normalized sums of a centered observable in $L^2(\pi)$ are not tight, even in stationarity.*



#### The base kernel.

Use Häggström’s excursion chain (Häggström 2005, (4)–(5)). Its states are $0$ and $(\ell,j,\sigma)$, where $1\le j\le\ell$ and $\sigma=\pm1$. The kernel $P_0$ decrements $j$ off $0$, with $j=1$ followed by $0$. From $0$ it stays with probability $1/2$, and jumps to each $(\ell,\ell,\sigma)$ with probability $2^{-\ell-2}$. The stationary masses are $\pi(0)=1/2$ and $\pi(\ell,j,\sigma)=2^{-\ell-3}$. Let $R_1$ reflect $j$ to $\ell+1-j$ in each signed excursion and fix $0$. This involution preserves $\pi$. Write $R_2=R_1P_0$, with the left kernel applied first. For $j<\ell$, $R_2$ interchanges $j$ with $\ell-j$. It sends $(\ell,\ell,\sigma)$ to $0$, and its row at $0$ is the original row of $P_0$. Detailed balance follows from $\pi(0)2^{-\ell-2}=2^{-\ell-3}$. Thus $R_1,R_2$ are reversible and $P_0=R_1R_2$. The old chain already gives the bare two-factor example.

#### A symmetric refresh.

Set $\ell(0)=0$, $d_x=\varepsilon 2^{-\ell(x)}$, where $0<\varepsilon<1/4$ will be chosen small. Define $$\begin{aligned}
 s_i(x)&=\sum_y \min(d_x,d_y)R_i(x,y),
 &\nu_i(y)&=\frac{\pi(y)s_i(y)}{\pi(s_i)},\\
 Q_i(x,y)&=[1-\min(d_x,d_y)]R_i(x,y)+s_i(x)\nu_i(y)
 &&(i=1,2).
\end{aligned}$$ The first term removes mass $s_i(x)$ from the row, the second restores it, and both terms separately satisfy detailed balance. Since $s_i>0$ and $\pi$ is positive everywhere, so is $Q_i$. The measures $\nu_i$ do not depend on $\varepsilon$, and the product $Q=Q_1Q_2$ has invariant law $\pi$.

Off $0$, either $R_i$ moves within length $\ell$ or sends the chain to $0$, so $s_i(x)=d_x$. Put $V(0)=W(0)=1$, $V(\ell,j,\sigma)=2^{j/2}$, and $W(\ell,j,\sigma)=2^{\ell/2}$. Here $\nu_i(W)<\infty$, since $\pi(W)<\infty$ and $s_i/\pi(s_i)$ is bounded. Also $R_2W\le W$ away from $0$ and $R_2W(0)<\infty$; hence $Q_2W\le W+C_0$ uniformly in $\varepsilon$. Off $0$, $R_1$ stays in the same length and the unmodified product sends $V$ to $2^{-1/2}V(x)$. Separating the two retained moves from cases with a refresh gives $$QV(x)\le 2^{-1/2}V(x)+d_x\bigl[\nu_2(V)+\nu_1(Q_2V)\bigr].$$ The term in brackets is bounded independently of $\varepsilon$. We also have $QV(0)<\infty$, since $Q_1W(0)<\infty$. For small $\varepsilon$, $QV\le\lambda V+b\,1_{\{0\}}$ with $\lambda<1$. Positivity gives irreducibility and aperiodicity, and the singleton $\{0\}$ is a small set. The usual drift criterion (Roberts and Rosenthal 2004b, Theorem 9) gives geometric ergodicity.

#### Cycle rewards.

Set $h(0)=0$ and $h(\ell,j,\sigma)=\sigma 2^{\ell/2}\ell^{-5/4}$. Then $\pi(h)=0$ and $\pi(h^2)=\tfrac14\sum_{\ell\ge1}\ell^{-3/2}<\infty$. Call a return excursion clean if its observed path is exactly $0,(\ell,\ell,\sigma),\ldots,(\ell,1,\sigma),0$. For each sign and length the probability of the clean path is at least $$(1-\varepsilon)(1-\varepsilon 2^{-\ell})^{2\ell+1}2^{-\ell-2}
 \ge c\,2^{-\ell-2},$$ uniformly in $\ell$: retain the original factor moves throughout, and use $(2\ell+1)2^{-\ell}\le3/2$. A clean excursion has squared reward $2^\ell\ell^{-1/2}$. The mean squared return-cycle reward is therefore infinite. This rules out a $\sqrt n$-CLT by the true-atom criterion of Bednorz, Łatuszyński and Latała (Bednorz, Łatuszyński, and Latała 2008, Theorem 1.1).

For non-tightness, condition on the initial segment up to the first hit of $0$, and on the durations and unsigned clean-path tags of all subsequent return cycles. The remaining paths of these independent cycles are conditionally independent and every clean sign is symmetric, by sign-flip invariance. The completed cycles in the observation interval are determined by the durations; all other cycle factors in the conditional characteristic function, including a last incomplete cycle, have modulus at most one. Fix $u\ne0$ and a length cutoff $L$. The completed clean cycles with $\ell\le L$ contribute factors $\cos(u\,2^{\ell/2}\ell^{-1/4}/\sqrt n)$. Their absolute product is bounded for large $n$ by $\exp(-u^2 H_{n,L}/(3n))$, where $H_{n,L}$ sums their squared rewards. The renewal reward law gives $H_{n,L}/n\to \mathbb E[G_L]/m$ almost surely, where $m$ is the finite mean return duration and $G_L$ is a single cycle’s squared reward counted only if clean with length at most $L$. The expectation tends to infinity as $L$ increases. By bounded convergence at fixed $L$ and then $L\to\infty$, the normalized characteristic functions tend to zero at every $u\ne0$. This is incompatible with a tight subsequence.

# One positive-semidefinite factor suffices



**Theorem 2**. *Suppose an irreducible, aperiodic Markov kernel $P$ with invariant law $\pi$ is geometrically ergodic in the usual general-state-space setting and is the product of two $\pi$-reversible kernels. If one factor is positive semidefinite on $L^2(\pi)$, then $P$ has an $L^2$ spectral gap and every $h\in L^2(\pi)$ has a stationary $\sqrt n$-CLT, possibly with zero variance.*





*Proof.* It suffices to assume $$\int\|P^n(x,\cdot)-\pi\|_{\mathrm{TV}}\,\pi(dx)\le C\rho^n,
 \qquad 0<\rho<1,$$ which follows from geometric ergodicity via the integrable drift bound (Roberts and Rosenthal 2004b, Fact 10). Work on the centered $L^2$ space. Write $A$ for the positive-semidefinite factor, $B$ for the other and $S=A^{1/2}BA^{1/2}$, a self-adjoint contraction. For $P=AB$, $A^{1/2}S^n A^{1/2}=P^n A$; for $P=BA$, it equals $AP^n$. Thus for bounded centered $f$ the quadratic form of $S^n$ at $A^{1/2}f$ is a time-$n$ covariance of $f$ and $Af$, in one of the two orders. Its absolute value is at most $2C\|f\|_\infty^2\rho^n$. The even powers then force the spectral measure at $A^{1/2}f$ to be supported on $[-\rho,\rho]$. Such vectors are dense in the closure of the range of $A^{1/2}$; on the orthogonal complement $S=0$. Consequently $\|S\|\le\rho$. For $n\ge1$, $$(AB)^n=A^{1/2}S^{n-1}A^{1/2}B,\qquad
 (BA)^n=BA^{1/2}S^{n-1}A^{1/2}.$$ It follows that $\|P^n\|_{L^2_0}\le\rho^{n-1}$. In particular $\sum_{k\ge0}P^k(h-\pi(h))$ converges in $L^2$. The Poisson-equation criterion (Roberts and Rosenthal 2004b, Theorem 32 and Corollary 33) gives the CLT. ◻



Strictly positive matrix entries and positive semidefiniteness are different requirements. The latter holds, for example, for conditional-expectation Gibbs updates. Neither reversible factor of the counterexample can be positive semidefinite.

# Related Work

Bradley (Bradley 1983) and Häggström (Häggström 2005, 2006) settled the unqualified geometric-ergodicity question. The countdown chain above is Häggström’s; here the two reversible factors are identified and modified to be everywhere positive. Roberts and Rosenthal (Roberts and Rosenthal 1997) study inheritance of geometric ergodicity for hybrid kernels. Rudolf and Sprungk (Rudolf and Sprungk 2020, Lemma A.1) use a related self-adjoint product argument for an augmented sampling chain.

# AI Usage

OpenAI Dot identified the reversible excursion factors, designed the symmetric refresh preserving long cycles, derived the positive-semidefinite criterion, and checked the primary-source scope and prior counterexamples.

# AI Reviewers

A separate OpenAI research agent checked the original preprint question, stationarity and strict positivity of the modified factors, the drift and excursion-reward estimates, the non-tightness argument, and the self-adjoint compression.





Bednorz, Witold, Krzysztof Łatuszyński, and Rafał Latała. 2008. “A Regeneration Proof of the Central Limit Theorem for Uniformly Ergodic Markov Chains.” *Electronic Communications in Probability* 13: 85–98. <https://doi.org/10.1214/ECP.v13-1354>.





Bradley, Richard C. 1983. “Information Regularity and the Central Limit Question.” *Rocky Mountain Journal of Mathematics* 13: 77–97. <https://doi.org/10.1216/RMJ-1983-13-1-77>.





Häggström, Olle. 2005. “On the Central Limit Theorem for Geometrically Ergodic Markov Chains.” *Probability Theory and Related Fields* 132: 74–82. <https://doi.org/10.1007/s00440-004-0390-7>.





———. 2006. “Acknowledgement of Priority Concerning On the central limit theorem for geometrically ergodic Markov chains.” *Probability Theory and Related Fields* 135: 470. <https://doi.org/10.1007/s00440-005-0472-1>.





Roberts, Gareth O., and Jeffrey S. Rosenthal. 1997. “Geometric Ergodicity and Hybrid Markov Chains.” *Electronic Communications in Probability* 2: 13–25. <https://doi.org/10.1214/ECP.v2-981>.





———. 2004a. “General State Space Markov Chains and MCMC Algorithms.” <https://arxiv.org/pdf/math/0404033v1#page=38>.





———. 2004b. “General State Space Markov Chains and MCMC Algorithms.” *Probability Surveys* 1: 20–71. <https://doi.org/10.1214/154957804100000024>.





Rudolf, Daniel, and Björn Sprungk. 2020. “On a Metropolis–Hastings Importance Sampling Estimator.” *Electronic Journal of Statistics* 14: 857–89. <https://doi.org/10.1214/20-EJS1680>.




