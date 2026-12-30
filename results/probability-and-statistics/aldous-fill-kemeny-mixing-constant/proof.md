# Original questions

For an irreducible reversible continuous-time chain with semigroup $P_t$ and stationary law $\pi$, write $$K=\tau_0=\sum_{i,j}\pi_i\pi_j\mathbb E_iT_j,\qquad
 \bar d(t)=\max_{i,j}\|P_t(i,\cdot)-P_t(j,\cdot)\|_{\mathrm{TV}},
 \qquad
 \tau_1=\inf\{t:\bar d(t)\le e^{-1}\}.$$ Here $T_j$ is the first hitting time of $j$, with $T_j=0$ when starting at $j$. Let $\tau_2$ be the inverse spectral gap and $M=\tau_1^{(2)}$ the worst, over starting states, of the minimum mean of a randomized stopping time with terminal law $\pi$. Aldous and Fill (Aldous and Fill 2002) ask:

> “(a) Is $\tau_1\le\tau_0$? (b) Is $\tau_2\le\tau_1^{(2)}$?” *[Aldous–Fill, Open Problem 4.48, Chapter 4 draft dated 1994 (compiled 2002)](https://www.stat.berkeley.edu/users/aldous/RWG/Book_Ralph/Ch4.S7.html)*

In the monograph the variation threshold of a discrete-time chain means the threshold of its rate-one continuization, whereas its different, integer-time threshold has separate notation. We use the former convention. The relaxation time uses the ordinary spectral gap, not the absolute gap of the discrete transition matrix.

# The exact variation envelope

Let $G_k(x)=e^{-kx}\sum_{j=0}^{k-1}(kx)^j/j!$, the survival function at $x$ of the average of $k$ independent rate-one exponentials.



**Theorem 1**. *For each $N\ge2$ and $x>0$, over all $N$-state irreducible reversible continuous-time chains, $$\sup \bar d(xK)=\max_{1\le k<N}G_k(x).$$ Thus the sharp factor comparing the pairwise variation threshold at level $0<\varepsilon<1$ to $K$ is $\max_{1\le k<N}G_k^{-1}(\varepsilon)$.*



Write $Q$ for the generator and $\lambda_i>0$, $1\le i<N$, for the nonzero eigenvalues of $-Q$. The eigentime identity gives $K=\sum_i1/\lambda_i$. For small $h>0$, $I+hQ$ is a reversible stochastic matrix with nonnegative eigenvalues. Jerison’s spectral separation theorem (Jerison 2013, Theorem 1.4) says each row of $(I+hQ)^{\lfloor t/h\rfloor}$ dominates $\pi$ times the probability that a sum of independent geometric variables with success parameters $h\lambda_i$ is at most $\lfloor t/h\rfloor$. Multiplying the geometric variables by $h$ and letting $h\downarrow0$ gives independent exponentials $E_i/\lambda_i$, where the $E_i$ have rate one. Thus every row of $P_t$ contains the same measure $\pi\,\mathbb P(\sum_i E_i/\lambda_i\le t)$. Subtracting it from both rows bounds their TV distance by the remaining mass. At $t=xK$ this gives $$\bar d(xK)\le
 \mathbb P\!\left(\sum_i w_i E_i>x\right),
 \qquad w_i=\frac{1}{K\lambda_i},\quad \sum_iw_i=1 .$$ The exponential-weight extremal theorem of Abbe, Huang and Telatar (Abbe, Huang, and Telatar 2013) says that, at each fixed $x>0$, the maximum over this simplex has $k$ equal positive weights and all other weights zero, for some $1\le k<N$. This gives the upper bound.

For sharpness, on $0,\ldots,N-1$ give $i\to i-1$ rate $r_i>0$ and its reverse rate $\delta>0$. These rates define a reversible chain on the path. As $\delta\downarrow0$ the semigroup tends to that of pure death with state zero absorbing. The limiting nonzero eigenvalues of $-Q$ are $r_i$ by triangularity, so $K\to\sum_i1/r_i$. The row from $N-1$ has TV distance from the absorbing row exactly the survival probability of $\sum_i E_i/r_i$. Put $k$ of the rates equal to one, and after the first limit let the other rates tend to infinity. At time $xK$ this gives $G_k(x)$. Continuity of matrix exponentials, eigenvalues as a multiset, and the Erlang law justifies both limits. This proves sharpness of the envelope. For any $x$ below the stated sharp threshold factor, one term is strictly above $\varepsilon$, so some irreducible chain has $\bar d(xK)>\varepsilon$. This proves sharpness of the factor too.

# The sharp factor at the original threshold

Let $c_4$ be the unique root of $G_4(c_4)=e^{-1}$. We verify $G_4(x_0)>e^{-1}>G_k(x_0)$ for every $k\ne4$ at $x_0=10879/10000$. For $k\ge227$, Cantelli’s inequality gives $$G_k(x_0)\le [1+k(x_0-1)^2]^{-1}<e^{-1},$$ since the denominator exceeds $11/4>e$ already at $k=227$. For $1\le k\le226$, the sign is that of $$\sum_{j=0}^{k-1}\frac{(kx_0)^j}{j!}-e^{kx_0-1}.$$ These signs are checked with exact integer arithmetic. For $y\ge0$, enclose $e^y$ by its Taylor sum through order $m$, and that sum plus $$\frac{y^{m+1}}{(m+1)!}\,\frac{1}{1-y/(m+2)}
 \qquad (y<m+2),$$ since subsequent terms have ratios at most $y/(m+2)$. The same calculation gives $1.08799817<c_4<1.08799818$. Each $G_k$ decreases strictly, so only $k=4$ maximizes the quantile. By Theorem 1, five states suffice to approach $c_4$ using all four downward rates equal to one.

For an explicit three-state refutation, take both downward rates one and both upward rates $\delta=1/256$. The nonzero eigenvalues of $-Q$ are $1+\delta\pm\sqrt\delta$, so $K=2(1+\delta)/(1+\delta+\delta^2)\le2$. A common downward Poisson clock and one rate-$\delta$ upward clock couple each endpoint row at time 2 to its pure-death row with error at most $2\delta$. Consequently $\bar d(2)\ge3e^{-2}-4\delta>e^{-1}$, using $(3-e)/e^2>4/121>1/64$. Thus $\tau_1>K$. For two states there is only one nonzero rate $\lambda$, so $\bar d(t)=e^{-\lambda t}$ and $\tau_1=K$.

# Sharp factor one for exact stopping

Let $f$ be a real mean-zero gap eigenfunction, $Qf=-\lambda_1f$, and pick $i$ with $f(i)=\max f>0$. For any finite-mean stopping time $U$ from $i$ with terminal law $\pi$, optional Dynkin’s formula (first for $U\wedge n$, then by boundedness and integrability) gives $$f(i)=\lambda_1\,\mathbb E_i\int_0^U f(X_s)\,ds
 \le\lambda_1 f(i)\,\mathbb E_iU.$$ Hence $M\ge1/\lambda_1=\tau_2$. The same proof in discrete time uses the telescoping martingale for $(I-P)f=\lambda_1 f$. On two states $K=\tau_2$, and waiting until an independent stationary target is first hit gives a stopping time of mean $K$ from every state, proving equality.

# Related work

The eigentime identity and exact-stopping framework are due to Aldous and Fill. Jerison proves the spectral separation bound and uses biased paths in his examples. Abbe, Huang and Telatar solve the exponential-weight optimization. Combining these results gives the exact pairwise-TV envelope and sharp threshold here.

Open Problem 4.48 had already been answered by [Shmalo (2026)](https://doi.org/10.5281/zenodo.24201020) (manuscript dated 13 October, [first deposit 9 November](https://doi.org/10.5281/zenodo.24069929); revised 12 November). His Theorem 1 proves the negative answer to (a) using the same biased three-state family for every $0<\varepsilon\le1/100$, and gives the Erlang lower-limit family including the value $t_4/4$. His Theorem 2 proves the affirmative answer to (b), including the stronger every-starting-state estimate and sharpness on two states. The present note retains the derivation of the exact fixed-size pairwise envelope and sharp upper factor using Jerison’s spectral separation theorem and the exponential-weight extremal theorem of Abbe, Huang and Telatar. [Loevseth’s preprint of 26 December 2026](https://hexagonmath.org/pdf/2612.08757v1) credits Vázquez Velasco’s 22 December result S0190 with the matching stationarity and separation envelopes, which also give the pairwise envelope by the standard inequalities. The within-day chronology of these refinements has not been established. Neither original clause is claimed as a first resolution here.

# AI Usage

OpenAI Dot derived the sharp path limit and witnesses, combined the spectral and exponential estimates, and established the exact finite comparisons.

# AI Reviewers

An independent agent checked both original questions, verified the sharpness and exact comparisons, and supplied the short eigenfunction proof. A later independent review verified the earlier resolution of both original clauses.





Abbe, Emmanuel, Shao-Lun Huang, and Emre Telatar. 2013. “Proof of the Outage Probability Conjecture for MISO Channels.” *IEEE Transactions on Information Theory* 59 (5): 2596–2602. <https://doi.org/10.1109/TIT.2013.2240762>.





Aldous, David, and James Allen Fill. 2002. *Reversible Markov Chains and Random Walks on Graphs*. <https://www.stat.berkeley.edu/users/aldous/RWG/book.pdf>.





Jerison, Daniel. 2013. “General Mixing Time Bounds for Finite Markov Chains via the Absolute Spectral Gap.” <https://arxiv.org/abs/1310.8021>.

Shmalo, Yitzchak. 2026. “The Variation Threshold, Kemeny’s Constant and Stationary Times of Reversible Markov Chains.” Zenodo, first deposit 9 November 2026, revised 12 November 2026. [First version](https://doi.org/10.5281/zenodo.24069929); [revised version](https://doi.org/10.5281/zenodo.24201020).

Loevseth, Zackary. 2026. “Best Constants Between Mixing Times and Hitting Times of Reversible Markov Chains.” Hexagon preprint 2612.08757v1, 26 December 2026. <https://hexagonmath.org/pdf/2612.08757v1>.
