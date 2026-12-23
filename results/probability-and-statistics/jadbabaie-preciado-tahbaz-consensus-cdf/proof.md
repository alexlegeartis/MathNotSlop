# Original question

Jadbabaie (Jadbabaie 2009, slide 14) asked for the distribution of the limiting consensus value, contrasting the open question with the known mean and variance. Preciado, Tahbaz-Salehi and Jadbabaie (Preciado, Tahbaz-Salehi, and Jadbabaie 2010, abstract and §I) restated it for asymmetric random consensus algorithms and studied independent directed edge attempts on a connected candidate graph.

> A complete characterization of the distribution of the asymptotic value for general asymmetric random consensus algorithms.*Open problem stated in (Preciado, Tahbaz-Salehi, and Jadbabaie 2010, abstract).*

We give an exact distribution characterization under i.i.d. averaging and almost-sure consensus. Finite support makes the resulting bounds finite sums, as in their model. No conclusion for dependent sequences or formula for a density is asserted.

Let $W_i$ be i.i.d. row-stochastic matrices and assume $P_t=W_t\cdots W_1$ sends every initial opinion vector to consensus almost surely. Applying this to a coordinate basis gives $P_t\to\boldsymbol1 d^\top$ almost surely for a random probability vector $d$. Write $m=\mathbb E d$, $C=\operatorname{Cov}(d)$, $S=\ker C$, and let $\Pi$ be orthogonal projection onto $S^\perp$. For $y\in\mathbb R^n$ and an initial $x$, define $$J(y)=[m^\top y-2\|\Pi y\|,\ m^\top y+2\|\Pi y\|],\qquad
 I_t=\bigcap_{j=0}^t J(P_jx),\quad P_0=I .$$



**Theorem 1**. *There are a block length $T$ and a constant $\delta>0$, depending only on the matrix law, such that for every initial vector $x$, threshold $a$, and integer $k\ge0$, at $t=kT$ $$\mathbb P(\sup I_t\le a)\le \mathbb P(d^\top x\le a)
                    \le \mathbb P(\inf I_t\le a),$$ and the gap between the bounds is at most $(1-\delta)^k$. Moreover $$\mathbb P(d^\top x=a)
 =\mathbb P\{\exists t\ge0:\ P_tx\in S,\ m^\top P_tx=a\}.$$ For finite support, each reachable value on the right is an atom, and no other atoms exist.*



# Invariant deterministic directions

Removing the first matrix gives $d\overset d=W^\top d'$, where $d'$ is independent of $W$ and has the law of $d$. For every $s\in S$, $d^\top s=m^\top s$ almost surely. Hence $$\mathbb E\big[(d'^\top Ws-m^\top s)^2\mid W\big]=0
 \quad\text{almost surely}.$$ For each basis vector of $S$ this expression is continuous in $W$, so vanishes throughout the support. Thus $W S\subset S$ and $m^\top Ws=m^\top s$ on $S$. The constants span a subspace of $S$.

Conditional on the current state $y$, future consensus has law $d'^\top y$. Decompose $y=s+\Pi y$ with $s\in S$; since $\|d'-m\|\le2$, the future value lies in $J(y)$ almost surely. In particular all $I_t$ are nonempty almost surely and contain the ultimate consensus. When $S=\mathbb R^n$, that value is deterministic and the theorem is immediate.

The known first two moments (Tahbaz-Salehi and Jadbabaie 2010; Preciado, Tahbaz-Salehi, and Jadbabaie 2010) give $m^\top$ and $\mathbb E[(d^{\otimes2})^\top]$ as the invariant rows of $\mathbb E W$ and $\mathbb E[W^{\otimes2}]$. These invariants are unique: the powers are $\mathbb E P_t$ and $\mathbb E[P_t^{\otimes2}]$, whose limits have identical rows. This supplies $m,C,S$ by finite linear algebra for finite-support models.

# Uniformly separated enclosures

Suppose $S\ne\mathbb R^n$. Let $\lambda>0$ be the smallest positive eigenvalue of $C$. For any unit $q\in S^\perp$, put $Z=d^\top q-m^\top q$. Then $|Z|\le2$, $\mathbb EZ=0$ and $\mathbb EZ^2\ge\lambda$. Thus $\mathbb EZ_+=\frac12\mathbb E|Z|\ge\lambda/4$. Splitting this expectation at $\lambda/8$ shows $$\mathbb P(Z\ge\lambda/8)\ge \lambda/16,\qquad
 \mathbb P(Z\le-\lambda/8)\ge \lambda/16 .$$

For $v\in\mathbb R^n$ write $\operatorname{osc}(v)=\max_i v_i-\min_i v_i$, and for a stochastic matrix $A$ let $$\Delta(A)=1-\min_{i,j}\sum_l\min(A_{il},A_{jl}).$$ The usual oscillation contraction inequality is $\operatorname{osc}(Av)\le\Delta(A)\operatorname{osc}(v)$; the coefficient is submultiplicative. Since $\Delta(P_t)\to0$ almost surely, choose a length $\ell$ with $\mathbb E\Delta(P_\ell)=b<1$. Independent blocks give $\mathbb E\operatorname{osc}(P_Tq)\le2b^{T/\ell}$ for $T$ a multiple of $\ell$. By Markov’s inequality we can choose $T$ so that, uniformly in $q$, $$\mathbb P\left(\operatorname{osc}(P_Tq)>
       \frac{\lambda}{16(1+2\sqrt n)}\right)\le\lambda/32 .$$ For finite support such an $\ell$ can be found by enumerating product blocks.

Both $d^\top q$ and $m^\top P_Tq$ lie in the coordinate range of $P_Tq$. Also $\|\Pi P_Tq\|\le\sqrt n\,\operatorname{osc}(P_Tq)$ since constants are in $S$. On the positive $Z$ event after removal of the small exceptional event, all of $J(P_Tq)$ is above $m^\top q+\lambda/16$. Similarly the negative event gives an interval below $m^\top q-\lambda/16$. Although $Z$ uses the ultimate value, each interval event is determined by the first $T$ steps and has probability at least $\delta=\lambda/32$.

For any $y\notin S$, write $y=s+r q$, $r=\|\Pi y\|>0$. Invariance of $S$ gives $J(P_Ty)=m^\top s+rJ(P_Tq)$. Thus from every such state, with probability at least $\delta$ each, the next finite enclosure lies in one of two disjoint ranges.

# Distribution and atoms

The events $\{a\in I_{kT},\,P_{kT}x\notin S\}$ decrease with $k$, because the intervals are nested and $S$ is invariant. Whenever this event holds, at least one of the two separated enclosure events excludes $a$ at the next block. Independence gives $$\mathbb P(a\in I_{kT},\,P_{kT}x\notin S)\le (1-\delta)^k.$$ If $P_t x\in S$, its interval is a singleton, so the CDF brackets have no discrepancy. Otherwise a discrepancy requires $a\in I_t$; this proves the uniform error. A lower bound for the mass at $a$ is $\mathbb P(P_t x\in S,\ m^\top P_t x=a)$, and an upper bound is $\mathbb P(a\in I_t)$. Their gap obeys the same estimate, and the lower event increases with time. This proves Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>. For finite support and algebraically specified data the brackets can be evaluated by finite sums and exact comparisons; no runtime bound for that enumeration is claimed.

# Three types in the original network model

In the equal-neighbor model of (Preciado, Tahbaz-Salehi, and Jadbabaie 2010), the candidate graph is connected, both orientations of each candidate edge are allowed, and all their activation probabilities are strictly between zero and one. Each agent averages its own old opinion and those of active incoming neighbors. To steer a nonconstant state near one of its extreme opinions, freeze its vertex as the root of a spanning tree. In tree order activate just the parent-to-child edge for $M$ consecutive steps per child. A child halves its deviation from its frozen parent each time. Taking $2^{-M}\le1/(8n)$ makes every final opinion lie within $1/8$ of the original width from the root opinion. Each prescribed word has positive probability. The two extreme roots therefore yield disjoint possible ranges. This shows $S=\operatorname{span}\{\boldsymbol1\}$, so here atoms are exactly finite-time agreement values.

On a complete candidate graph, a round with all directed edges present gives exact uniform averaging. It occurs almost surely eventually, so the law is purely atomic.

On a path with at least three vertices, start with a nonconstant monotone vector. For every neighboring pair, their old midpoint separates the possible new opinions of the two endpoints, since any other neighbors are farther outward. Thus monotonicity persists. Each leaf moves inward by at most half its adjacent gap, and these two gaps sum to at most the width. The width remains positive at every finite time, and the law is atomless.

On the three-vertex path start at $(0,1,0)$. If both leaves listen to the center and the center listens to exactly one leaf, all three move to $1/2$, giving an atom. If just the left leaf listens to the center, then just the center listens to the right leaf, the state becomes $(1/2,1/2,0)$. From there the conditional law is atomless by the previous argument. Both words have positive probability, so this law is mixed.

# Related Work

The mean, covariance and deterministic consensus observations used here are already present in (Tahbaz-Salehi and Jadbabaie 2010; Preciado, Tahbaz-Salehi, and Jadbabaie 2010). Finite-time agreement for deterministic gossip products is studied in (Shi et al. 2016); we link reachable values to the atoms of a *random limiting law*. The geometric enclosure argument applies even when a deterministic terminal value is determined before actual finite-time agreement. It does not characterize the regularity of the nonatomic part.

# AI Usage

OpenAI Dot developed the covariance-subspace enclosure, the uniformly separating block argument, and the exact atom formula and directed-network examples.

# AI Reviewers

An independent OpenAI Dot pass checked the exact original scope, subspace invariance and finite brackets, the quantitative separation and path examples.





Jadbabaie, Ali. 2009. “Information Aggregation in Complex Dynamic Networks.” CDC semi-plenary, slide 14. <https://web.mit.edu/~jadbabai/www/CDCSemiPlenary09Final.pdf#page=14>.





Preciado, Victor M., Alireza Tahbaz-Salehi, and Ali Jadbabaie. 2010. “On Asymptotic Consensus Value in Directed Random Networks.” <https://arxiv.org/abs/1004.3527>.





Shi, Guodong, Bo Li, Mikael Johansson, and Karl Henrik Johansson. 2016. “Finite-Time Convergent Gossiping.” *IEEE/ACM Transactions on Networking* 24 (5): 2782–94. <https://people.kth.se/~kallej/papers/multiagent_ieeeton16finite.pdf>.





Tahbaz-Salehi, Alireza, and Ali Jadbabaie. 2010. “Consensus over Ergodic Stationary Graph Processes.” *IEEE Transactions on Automatic Control* 55 (1): 225–30. <https://doi.org/10.1109/TAC.2009.2034054>.




