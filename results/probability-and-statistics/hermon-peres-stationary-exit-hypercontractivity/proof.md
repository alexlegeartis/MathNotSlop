# Question and answer

Let $P$ be a finite irreducible reversible Markov kernel with stationary law $\pi$, and use the continuous-time semigroup $H_t=e^{-t(I-P)}$. Write $L=I-P$, $\mathcal E(f)=\langle f,Lf\rangle_\pi$, and $T_B$ for the first entrance time into $B$. Hermon and Peres (Hermon and Peres 2018, sec. 3.2) define $$t_{\mathrm{ht}}=\inf\{t:\mathbb P_\pi(T_{A^c}>t)\le\pi(A)^{5/4}
 \text{ for every connected } A,\ 0<\pi(A)\le1/2\}.$$ Their question is whether

> $\displaystyle t_{\mathrm{ht}}\asymp t_{\mathrm{LS}}$

with absolute comparison constants for every such chain. Their logarithmic Sobolev time is$$t_{\mathrm{LS}}=\sup_{f:\mathcal E(f)>0}\operatorname{Ent}_\pi(f^2)/\mathcal E(f).$$

For $A\subsetneq\Omega$ nonempty, let $L_A$ be the killed Dirichlet operator on functions supported on $A$, $\lambda(A)>0$ its smallest eigenvalue, and put $$\kappa(\delta)=\max_{0<\pi(A)\le\delta}
 \frac{\log(1/\pi(A))}{\lambda(A)}.$$ For $\theta>0$, define $t_\theta(\delta)$ by the same exit-time threshold as above, replacing $5/4$ by $1+\theta$ and $1/2$ by $\delta$. Empty maxima are zero. Restricting to connected sets does not change either quantity: on a disjoint union of components, the eigenvalue is their minimum, while survival probabilities add and $\sum_i\pi(A_i)^{1+\theta}\le\pi(A)^{1+\theta}$.



**Theorem 1**. *For every $\theta>0$ and $0<\delta\le1/2$, with $\rho=2^{-\theta/2}$, $$t_\theta(\delta)\le\theta\kappa(\delta),\qquad
 \kappa(\delta)\le
 \frac{2(1+\sqrt\rho)}{\theta\rho(1-\sqrt\rho)}
 t_\theta(\delta).$$ In particular, $t_{\mathrm{ht}}\asymp t_{\mathrm{LS}}$.*



# Proof

Write $K_t^A=e^{-tL_A}$. The killed heat kernel has nonnegative entries and $$\mathbb P_\pi(T_{A^c}>t)=
 \langle 1_A,K_t^A1_A\rangle_\pi\le\pi(A)e^{-t\lambda(A)} .$$ This gives the first inequality directly, as in the original spectral comparison.

For the other direction, assume there are admissible sets and let $t=t_\theta(\delta)>0$. The defining inequalities hold at this time by finiteness and continuity. Fix $A$ of mass $\alpha\le\delta$ and $g\ge0$ supported on $A$. Let $q(s)=\inf\{a\ge0:\pi(g>a)\le s\}$ be the decreasing rearrangement. Set $$s_j=\alpha\rho^j,\quad t_0=0,\quad t_j=q(s_j)\ (j\ge1),\qquad
 d_j=t_{j+1}-t_j,\quad h_j=\min\{(g-t_j)_+,d_j\}.$$ We have $\pi(g>t_j)\le s_j$; when $d_j>0$, $\pi(g\ge t_{j+1})\ge s_{j+1}$ and $\|h_j\|_2^2\ge d_j^2s_{j+1}$. These inequalities allow atoms and ties. Let $U_j=\{g>t_j\}$. For $d_j>0$, positivity and the tail threshold yield $$\langle h_j,K_t^{U_j}h_j\rangle_\pi\le d_j^2 s_j^{1+\theta}.$$ Spectral Jensen gives a lower bound: $$\langle h_j,K_t^{U_j}h_j\rangle_\pi\ge
 \|h_j\|_2^2\exp[-t\mathcal E(h_j)/\|h_j\|_2^2].$$ Combining the inequalities, $$t\mathcal E(h_j)\ge \|h_j\|_2^2
 \log\frac{s_{j+1}}{s_j^{1+\theta}}
 \ge \tfrac12\theta\rho\,s_jd_j^2\log(1/\alpha).$$ Indeed, $\log\rho+\theta\log(1/s_j)\ge(\theta/2)\log(1/\alpha)$, since $\alpha\le1/2$. The zero increments contribute nothing.

For every pair $x,y$, the differences $h_j(x)-h_j(y)$ have the same sign and sum to $g(x)-g(y)$. Hence $$\sum_j\mathcal E(h_j)\le\mathcal E(g),\qquad
 \sum_j s_jd_j^2\le\frac{2t\mathcal E(g)}{\theta\rho\log(1/\alpha)}.$$ Finally $q(s)\le t_{j+1}$ for $s_{j+1}<s<s_j$, so $$\|g\|_2^2\le(1-\rho)\sum_j s_jt_{j+1}^2.$$ The identity $\sqrt{s_j}t_{j+1}=\sum_{i=0}^j\rho^{(j-i)/2}\sqrt{s_i}d_i$ and discrete convolution with the geometric kernel give $$\sum_j s_jt_{j+1}^2\le(1-\sqrt\rho)^{-2}\sum_j s_jd_j^2 .$$ Thus $$\|g\|_2^2\le\frac{2(1+\sqrt\rho)}{\theta\rho(1-\sqrt\rho)}
 \frac{t\,\mathcal E(g)}{\log(1/\alpha)}.$$ Replacing a real function by its absolute value cannot increase its Dirichlet energy. The Rayleigh quotient on $A$, followed by maximization over $A$, proves the second inequality.

Hermon and Peres already established $\kappa(1/2)\le t_{\mathrm{LS}}<17\kappa(1/2)$ in (Hermon and Peres 2018, Theorem 1.2). Taking $\theta=1/4,\delta=1/2$ completes the requested comparison, with explicit universal constants. $\square$

# Related Work

The original paper supplies both the small-set eigenvalue comparison with logarithmic Sobolev time and the killed spectral decay used in the easier direction. The remaining deterministic-time exit-tail comparison follows here by quantile truncation. Hermon’s subsequent work (Hermon 2023) characterizes relaxation and logarithmic Sobolev quantities in terms of stationary *mean* exit times, and in particular answers the earlier Aldous–Fill question. That weighted expected-exit characterization is distinct from the fixed-time tail threshold in this note. We make no claim about the modified logarithmic Sobolev questions in (Hermon and Peres 2018, sec. 7) or of absolute priority beyond the literature and problem collections checked.

# AI Usage

OpenAI Dot’s independent mathematics research agent developed the killed-kernel quantile argument, explicit comparison constants and source checks.

# AI Reviewers

A separate OpenAI Dot agent independently reviewed the original question, quantile and component reductions, spectral inequalities and discrete Hardy estimate. No formal verification is claimed.





Hermon, Jonathan. 2023. “Relaxation Times Are Stationary Hitting Times of Large Sets.” <https://arxiv.org/abs/2304.05878>.





Hermon, Jonathan, and Yuval Peres. 2018. “A Characterization of $L_2$ Mixing and Hypercontractivity via Hitting Times and Maximal Inequalities.” *Probability Theory and Related Fields* 170: 769–800. <https://doi.org/10.1007/s00440-017-0769-x>.




