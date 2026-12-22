# Original questions

Let $S$ be simple symmetric random walk on $\mathbb Z$ with $S_0=0$. For a fixed integer cap $L\ge2$, let $$\ell_n(x)=\sum_{j=1}^n\mathbf1_{\{S_j=x\}},\qquad
  \tau_N=\inf\{n\ge1:S_n=N\},$$ and let $B_N=\{\ell_{\tau_N}(x)\le L\text{ for every }x\}$. Time zero is not counted. Benjamini and Berestycki proved that $Q_N=\mathbb P(\,\cdot\,\mid B_N)$ converges weakly to a law $Q$ under which $S_n/n$ converges almost surely to a positive constant. In the first preprint they described this walk as

> “asymptotically ballistic but with an unknown speed.” *[2008 preprint abstract, p. 1](https://arxiv.org/pdf/0805.3326v1#page=1) (Benjamini and Berestycki 2010)*

They also anticipated

> “a central limit theorem for the position of the particle in Theorem 2 and 4.” *[2008 preprint, §3.3, p. 8](https://arxiv.org/pdf/0805.3326v1#page=8) (Benjamini and Berestycki 2010)*

The discrete result is Theorem 4 of the first preprint and [Theorem 5 of v3 and the journal version](https://arxiv.org/pdf/0805.3326v3#page=5). We address the discrete speed and fluctuations for this first-hit conditioning.

# Speed and endpoint variance



**Theorem 1**. *For indices $0\le i,j<L$, define $$K_{ij}=\binom{i+j}{i}2^{-i-j-1}\mathbf1_{\{i+j\le L-1\}}.$$ Let $\lambda=\lambda_1$ be the Perron eigenvalue of $K$, and choose an orthonormal eigenbasis $h^{(1)},\ldots,h^{(L)}$ with $h=h^{(1)}>0$. Write $$m=\sum_i i h_i^2,\qquad \gamma_L=(1+2m)^{-1},$$ $$\sigma_L^2=\sum_{k=2}^L\frac{\lambda+\lambda_k}{\lambda-\lambda_k}
       \left(\sum_i(i-m)h_i h_i^{(k)}\right)^2 .$$ Then $\sigma_L^2>0$. Under $Q$, $S_n/n\to\gamma_L$ almost surely and $$\frac{S_n-\gamma_L n}{\sqrt n}
   \ \Longrightarrow\ \mathcal N(0,4\gamma_L^3\sigma_L^2).$$ In particular, $\gamma_2=(4+\sqrt2)/7$ and $\sigma_2^2=1/(8\sqrt2)$.*



# The spatial chain

#### Finite first-hit conditioning.

Construct the walk using an independent stack of fair arrows at each site, reading one on each departure. Before $\tau_N$, let $D_x^{(N)}$ count crossings $x+1\to x$. Start the recursion at $D_{N-1}^{(N)}=0$. By net crossings, the number of departures from $x$ to $x+1$ is $D_x^{(N)}+1$ for $0\le x<N$, and $D_x^{(N)}$ for $x<0$. The last departure from a visited site below $N$ is to the right. Thus, given $D_x^{(N)}=i$, $D_{x-1}^{(N)}$ is the number of left arrows in the stack at $x$ before the $(i+1)$-st right arrow if $x\ge0$, and before the $i$-th right arrow if $x<0$, with zero right arrows requiring an empty prefix. This is a backward recursion through independent stacks. Its transition at $x\ge0$ is $\binom{i+j}{i}2^{-i-j-1}$ for $D_{x-1}^{(N)}=j$.

For $1\le x<N$, the local time at $x$ is $1+D_{x-1}^{(N)}+D_x^{(N)}$; at $x\le0$ it is $D_{x-1}^{(N)}+D_x^{(N)}$; at $N$ it is $1$. Thus the interior cap kills exactly the transitions removed in $K$. Given $D_0^{(N)}=i$, the cap at $x\le0$ has probability $g_i$ determined by the stacks at sites $x\le0$, independent of $N$. Here $g_i\ge2^{-i-1}>0$: if the first $i+1$ arrows at zero point right, the walk makes no visits below zero and the local time at zero is $i$. Symmetry of $K$ gives the finite conditional law $$Q_N(D_0^{(N)}=i_0,\ldots,D_{N-1}^{(N)}=i_{N-1})
 =\frac{g_{i_0}\prod_{x=0}^{N-2}K_{i_xi_{x+1}}
       \mathbf1_{\{i_{N-1}=0\}}}{g^{\mathsf T}K^{N-1}e_0}.$$ Since $K_{i0}K_{0j}>0$ for every $i,j$, $K$ is primitive. In the law of a fixed prefix ending at $i_\ell$, the remaining factor is $(K^{N-1-\ell})_{i_\ell,0}$. Perron–Frobenius therefore gives the limiting prefix law of the chain with $$T_{ij}=\frac{K_{ij}h_j}{\lambda h_i},
  \qquad
  \mathbb P_T(D_0=i)=\frac{g_i h_i}{\sum_jg_jh_j}.$$ The chain is primitive and reversible with stationary law $\pi_i=h_i^2$, and $\rho=\min_i T_{i0}>0$.

#### Identification on infinite paths.

We must still identify this chain with the full downcrossing counts $D_x$ of the walk under $Q$. The original theorem gives finite $\tau_m$ for every $m$ and an eventual stay to the right of a finite level. The local-time cap holds at every finite time by cylinder convergence. In particular all $D_x$ are finite and there are only finitely many negative-edge down steps altogether.

Fix integers $0\le\ell<m<N$. If any $y\in\{\ell,\ldots,m-1\}$ has $D_y^{(N)}=0$, then after first reaching $y+1$ the walk cannot return to $y$ before $\tau_N$. Consequently the counts on edges with $0\le x\le\ell$ are already complete by $\tau_m$. The law of this prefix counted only through $\tau_m$ converges from $Q_N$ to $Q$: on each $Q$-path with finite $\tau_m$ it is determined by a finite cylinder. The limiting probability under $Q_N$ of no zero in the specified range is, by prefix convergence, at most $(1-\rho)^{m-\ell-1}$. The stopped prefix law under $Q$ thus differs from the $T$-prefix law by at most this amount on every event. Sending $m$ to infinity identifies the full $Q$-counts with the $T$-chain.

# From spatial counts to the walk

The chance of an interval of $k$ successive states with no zero is at most $(1-\rho)^{k-1}$. By Borel–Cantelli, for all large $N$ the last zero before $N$ is within $O(\log N)$ of $N$, almost surely. A zero is an edge that is never crossed to the left. Each count is bounded by $L$, and the negative-edge history is finite. At $\tau_N$, the number of steps equals $N$ plus twice the number of left steps. Only the $O(\log N)$ nonnegative edges above the last zero can have further left steps below $N$, so $$\tag{1}
 \tau_N=N+2\sum_{x=0}^{N-1}D_x+O(\log N)+O_\omega(1).$$ The same zero below $M_n=\max_{j\le n}S_j$ bounds $M_n-S_n=O(\log M_n)$ almost surely for large $n$. The ergodic theorem in (1) gives $\tau_N/N\to1+2m$; inverting first hits and using the lag proves the speed.

For the centered function $f(i)=i-m$, solve $(I-T)\psi=f$ on the mean-zero subspace of $L^2(\pi)$. The sum of $f(D_x)$ differs by a bounded telescoping term from the martingale sum with increments $\psi(D_{x+1})-(T\psi)(D_x)$. These increments are bounded. The ergodic theorem gives convergence of the mean conditional variance to $\|\psi\|_\pi^2-\|T\psi\|_\pi^2$, so the bounded-increment martingale central limit theorem applies for the actual initial law. The isometry $u_i\mapsto h_i u_i$ conjugates $T$ to $K/\lambda$. Expanding the variance in its eigenbasis gives $\sigma_L^2$ above. Every non-Perron eigenvalue ratio lies strictly between $-1$ and $1$, and $f$ is nonconstant, so $\sigma_L^2>0$. Equation (1) then gives $$\frac{\tau_N-N/\gamma_L}{\sqrt N}
    \ \Longrightarrow\ \mathcal N(0,4\sigma_L^2).$$ For $t\in\mathbb R$ let $N_n=\lfloor\gamma_L n+t\sqrt n\rfloor+1$. The event $M_n<N_n$ is exactly $\tau_{N_n}>n$, whose normalized cutoff converges to $-t/\gamma_L^{3/2}$. This gives the stated variance for $M_n$ and hence for $S_n$, since their lag is $O(\log n)$. For $L=2$, the matrix has rows $(1/2,1/4)$ and $(1/4,0)$, yielding $\lambda=(1+\sqrt2)/4$, $\pi_1=(2-\sqrt2)/4$ and the displayed special values.

# Related Work

Benjamini and Berestycki (Benjamini and Berestycki 2010, Theorem 5) supply existence of the original path limit and its regeneration structure. Their discrete speed is given as a ratio of regeneration expectations. The backward count recursion is the usual discrete spatial local-time representation; compare Basdevant and Singh (Basdevant and Singh 2008, sec. 2) for its use on a cookie walk. Carper (Carper 2026) uses a branching representation to compute the speed of another locally biased walk, not a walk subject to a uniform local-time cap. The present argument uses the cap on adjacent counts and zero-count edges to identify the full count law with the finite reversible chain. We do not address the Brownian central limit question or conditioning at a deterministic time.

# AI Usage

OpenAI Dot derived the capped downcrossing matrix, proved the zero-edge identification in the actual conditioned path law, and computed the speed and variance from the spatial chain.

# AI Reviewers

A separate OpenAI research agent checked the finite conditional law, prefix identification, first-hit estimates, and martingale variance and inversion.





Basdevant, Anne-Laure, and Arvind Singh. 2008. “On the Speed of a Cookie Random Walk.” *Probability Theory and Related Fields* 141: 625–45. <https://doi.org/10.1007/s00440-007-0096-8>.





Benjamini, Itai, and Nathanaël Berestycki. 2010. “Random Paths with Bounded Local Time.” *Journal of the European Mathematical Society* 12 (4): 819–54. <https://doi.org/10.4171/JEMS/216>.





Carper, Patrick. 2026. “A Branching Process with Geometric Emigration and the Have Your Cookie and Eat It Random Walk.” <https://arxiv.org/abs/2609.06311>.




