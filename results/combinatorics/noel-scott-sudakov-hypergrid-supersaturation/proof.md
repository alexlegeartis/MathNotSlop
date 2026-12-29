# Original question

For fixed positive integers $r,k$, Noel, Scott and Sudakov (Noel, Scott, and Sudakov 2018, Conjecture 7.2) ask whether there is $c(r,k)>0$ such that every subset $S$ of $\{0,\ldots,r\}^n$ has at least $c(r,k)n^k(|S|-kM)$ comparable pairs, where $M$ is the central rank size. They posed this in 2016 (preprint p. 28), and retained it in the journal paper (p. 280). We use the coordinatewise order and write $|x|=\sum_i x_i$.



**Theorem 1**. *For every $r,k\ge1$ there is $c(r,k)>0$ such that for all $n\ge1$ and $S\subseteq\{0,\ldots,r\}^n$, $$\#\{(x,y)\in S^2:x<y,\ |y|-|x|\ge k\}
 \ \ge\ c(r,k)n^k(|S|-kM).$$*



# Uniform-rank kernels

Let $R_m(s)=[z^s](1+z+\cdots+z^r)^m$, taken as zero off its support, so $M=R_n(\lceil rn/2\rceil)$. The ranks are symmetric and log-concave by convolution of log-concave sequences without internal zeros. We use the recursive product kernel of Falgas–Ravry, Räty and Tomon (Falgas–Ravry, Räty, and Tomon 2026, sec. 4). In dimension $m$, put $$a_i=\frac{R_{m-1}(s-i)}{R_m(s)},\qquad
 b_i=\frac{R_{m-1}(s+1-i)}{R_m(s+1)} .$$ These are the last-coordinate laws at ranks $s,s+1$. There is a coupling in which that coordinate either stays put or increases by one. Indeed its crossing mass must be $D_i=\sum_{j\le i}(a_j-b_j)$, and $0\le D_i\le a_i$. The lower bound follows from log-concavity: the $b_i/a_i$ ratio increases with $i$, with zeros treated by cross multiplication and with the support shifted weakly to the right. For the upper bound, the $b$-law shifted down one has the same unnormalized weights as $a$ where they overlap, potentially an extra atom at $-1$, and no terminal atom at $r$; hence it is stochastically no larger than $a$. These two distribution comparisons give the stated bounds on $D_i$.

At a given vertex with last coordinate $i$, increase that coordinate with probability $h_{m,s}(i)=D_i/a_i$, and otherwise perform the recursive rank increment on the first $m-1$ coordinates, leaving the last one fixed. For $m=1$ the transition is deterministic. A branch without an available move has probability zero. The initial prefix is uniform conditionally on the last coordinate, so both branches produce a uniform prefix at its required rank. This constructs a kernel taking one uniform rank to the next. In an arbitrary fixed coordinate order, with prefix ranks $s_j=\sum_{\ell=1}^j x_\ell$, an edge increasing position $m$ has probability exactly $$\label{eq:product}
 h_{m,s_m}(x_m)\prod_{j=m+1}^n(1-h_{j,s_j}(x_j)).$$ Averaging each rank kernel over uniform coordinate permutations preserves its uniform-rank property.

# Central edge probabilities

We first show, uniformly when $m$ is large and $r/4\le s/m\le3r/4$, that $h_{m,s}(i)\asymp_r m^{-1}$ for $0\le i<r$. Set $N=m-1$, and tilt the uniform law on $\{0,\ldots,r\}$ to weights proportional to $e^{\lambda j}$ with mean $s/N$. The parameter stays in a compact interval and its variance $\sigma^2$ is bounded away from zero. Let $\phi$ be the characteristic function of its centered variable and let $$F_N(u)=\frac{1}{2\pi}\int_{-\pi}^{\pi} e^{-iu\theta}\phi(\theta)^N\,d\theta.$$ At integer $u$ this is the probability that the sum of $N$ tilted digits is $s+u$. Uniformly for $|u|\le r+2$, $$\sqrt N F_N(u)=g_\sigma+o(1),\quad
 N F_N'(u)=o(1).$$ $$N^{3/2}F_N''(u)=-g_\sigma/\sigma^2+o(1),
 \qquad g_\sigma=(2\pi\sigma^2)^{-1/2}.$$ For these estimates rescale $\theta=v/\sqrt N$ in the differentiated integrals. Near zero, the expansion $\log\phi(\theta)=-\sigma^2\theta^2/2+O(|\theta|^3)$ and the uniform bound $e^{-c\theta^2}$ on $|\phi|$ give domination by a polynomial times a Gaussian. Away from zero, the modulus is uniformly less than one because both digits zero and one have probabilities bounded away from zero. The limiting odd integrand for the first derivative has integral zero. Consequently $(\log F_N)''(u)=-1/(N\sigma^2)+o(1/N)$ uniformly on this real interval.

Define $Q_i=R_{m-1}(s+1-i)/R_{m-1}(s-i)=e^{-\lambda}F_N(1-i)/F_N(-i)$. Integrating the log curvature over adjacent unit intervals gives $Q_{i+1}-Q_i\asymp_r m^{-1}$. The $a_i$’s, proportional to $e^{\lambda i}F_N(-i)$, are bounded away from zero, and $Q_i\asymp_r1$. Set $\bar Q=\sum a_iQ_i$. Since $b_i=a_i Q_i/\bar Q$, $$h_{m,s}(i)=\frac{\sum_{u\le i<v} a_u a_v(Q_v-Q_u)}{a_i\bar Q}.$$ This proves the claim, with the lower bound furnished by $u=i,v=i+1$. Also $h_{m,s}(r)=0$.

Now fix $x$ with $3r/8\le |x|/n\le5r/8$, and fix the coordinate to increment. At least $3n/8$ coordinates can be incremented. Conditional on the fixed coordinate’s randomly permuted position $m$, the other coordinates appear in uniform random order. For any prefix of length $j$ the conditional probability of leaving the rank-per-coordinate band $[r/4,3r/4]$ is $O_r(e^{-c_r j})$, by the bounded sampling-without-replacement Hoeffding inequality; the prescribed coordinate changes the sum from its unconstrained expectation by at most $r$. The same inequality for indicator digits shows that any block of length $\ell$ contains $\Omega(\ell)$ incrementable coordinates except with probability $O(e^{-c\ell})$. In particular $\mathbb E[h_{m,s_m}(x_m)\mid m]\le C_r/m$, increasing the constant for bounded $m$.

Put $L=\max\{m,\lceil\sqrt n\rceil\}$. Except on an event of conditional probability $O_r(e^{-c_r L})$, all prefixes $j\ge L$ stay in the middle band and every full block $(2^aL,2^{a+1}L]\subseteq[1,n]$ has a positive proportion of incrementable coordinates. This follows by summing the exponential bounds over the prefixes and blocks. In a full block, the lower bound $h_{j,s_j}(x_j)\ge c_r/j$ for these coordinates makes its continuation product at most $e^{-\eta_r'}$ for some $\eta_r'>0$. There are $\lfloor\log_2(n/L)\rfloor$ full blocks. On the good event the product in the recursive product formula is therefore at most $C_r(L/n)^{\eta_r}$ for some $\eta_r>0$. The conditional mean edge probability is at most $$\frac{C_r}{m}(L/n)^{\eta_r}+C_r e^{-c_r\sqrt n}.$$ Since $m$ is uniform, averaging gives $O_r(n^{-1})$: the sum before division by $n$ over $m\le\lceil\sqrt n\rceil$ is $O_r(n^{-\eta_r/2}\log n)$, and the rest is $O_r(n^{-\eta_r}\sum_{m=1}^n m^{\eta_r-1})=O_r(1)$. Thus every edge from the indicated central band has averaged transition probability at most $C_r/n$.

# Thinning and counting

Compose these averaged rank kernels to obtain a random maximal chain $C$ uniform on each rank. Independently retain the chain vertex at rank $s$ with probability $R_n(s)/M$, obtaining a subchain $C'$. Every vertex of the whole grid belongs to $C'$ with probability $1/M$.

For comparable $x<y$ with gap at least $k$, suppose first that both endpoints are in the central band of the previous section. If the gap is $k$, there are at most $k!$ orders of the single-coordinate increments, so $\mathbb P(y\in C\mid x\in C)\le k!(C_r/n)^k$. The same bound for larger gaps follows inductively by conditioning on the first step, summing over a subprobability row. All intermediate ranks remain central. Thinning yields $\mathbb P(x,y\in C')\le C_{r,k}/(Mn^k)$. If at least one endpoint is outside the band, its rank size divided by $M$ is at most $(rn+1)e^{-c_r n}$, by Hoeffding for independent uniform digits and $M\ge(r+1)^n/(rn+1)$. Condition on the other endpoint belonging to $C$, use the trivial bound one for the conditional probability, and multiply by the two retention probabilities. This gives the same bound after increasing $C_{r,k}$; bounded $n$ can be absorbed as well.

When $C'$ contains $j$ vertices of $S$, at least $j-k$ pairs have gap at least $k$: pair the first with the $(k+1)$-st and all subsequent vertices when $j>k$. Their expected count is consequently at least $|S|/M-k$. Comparing with the pairwise probability bound proves the theorem.

# Related work and scope

The normalized product flow, permutation averaging and central-band method are from (Falgas–Ravry, Räty, and Tomon 2026), where the maximum-degree supersaturation bound uses logarithmic losses and a fixed positive excess fraction. The two-sided estimate and attenuation in the recursive product formula remove the loss for fixed $r$. Rank-dependent thinning removes the need to discard peripheral vertices or assume a fixed excess fraction. We do not determine the sharp constant or revisit the different Conjecture 7.1, already refuted as described in (Noel, Scott, and Sudakov 2018).

Pohoata and Zakharov ([2024, Theorem 2.1](https://arxiv.org/pdf/2112.02436#page=4)) previously proved that, writing $t=r+1$, a set of size at least $a(1+3t/n)M+b$ contains at least $bn^a/(a!t^a)$ comparable pairs, and their proof counts pairs of rank gap at least $a$. As observed by Ashkenazi ([2026, Remark 6.1](https://arxiv.org/pdf/2612.40703v1#page=24)), for fixed $t$ and $k\ge2$ this implies the ordinary comparable-pair inequality of Conjecture 7.2: if $e=|S|-kM$ is at least $7ktM/n$, take $a=k$ and $b=\lfloor e/2\rfloor$; otherwise take $a=k-1$ and $b=\lfloor M/2\rfloor$ for sufficiently large $n$. In the latter range the bound has order $Mn^{k-1}$, which suffices for $en^k$, but the rank-gap guarantee is only $k-1$. The Boolean case and the three-valued case were already established in the earlier literature cited in Ashkenazi ([2026, §1.5](https://arxiv.org/pdf/2612.40703v1#page=8)). The earlier Pohoata–Zakharov argument does not give the full near-threshold case $k=1$, $t\ge4$, nor the rank-gap refinement here for all excesses. Subsequently, Ashkenazi's preprint of December 24, 2026, ([Theorem 1.8](https://arxiv.org/pdf/2612.40703v1#page=8)), obtained the ordinary comparable-pair inequality with constants independent of $t$, a different strengthening.

# AI Usage

OpenAI Dot developed the two-sided transfer estimate, kept and bounded the recursive attenuation factors, and obtained the exact threshold by rank-dependent thinning. It also checked the primary question and searched for later results.

# AI Reviewers

A separate OpenAI reviewer checked the original scope, product kernel, uniform Fourier estimates, recursive attenuation and thinning proof.





Falgas–Ravry, Victor, Eero Räty, and István Tomon. 2026. “Dedekind’s Problem in the Hypergrid.” *Advances in Mathematics* 488: 110796. <https://doi.org/10.1016/j.aim.2026.110796>.





Noel, Jonathan A., Alex Scott, and Benny Sudakov. 2018. “Supersaturation in Posets and Applications Involving the Container Method.” *Journal of Combinatorial Theory, Series A* 154: 247–84. <https://doi.org/10.1016/j.jcta.2017.08.019>.

Pohoata, Cosmin, and Dmitriy Zakharov. 2024. [On the number of high-dimensional partitions](https://arxiv.org/abs/2112.02436). Proceedings of the London Mathematical Society 128(2): e12586. https://doi.org/10.1112/plms.12586.

Ashkenazi, Rotem. 2026. [Counting antichains in $[t]^n$ by flux, for large $t$](https://arxiv.org/abs/2612.40703v1). arXiv:2612.40703v1, submitted December 24, 2026.
