#### Original question.

A weak $Q$-copy is an image of an injective order-preserving map into $2^{[n]}$; extra relations are allowed. Let $\operatorname{La}(n,P,Q)$ be the largest number of such image subfamilies in a $P$-free family. Gerbner, Keszegh and Patkós proposed that a union of full levels attains $(1+o(1))\operatorname{La}(n,P,Q)$ (Gerbner, Keszegh, and Patkós 2017a, Conj. 1.4). Their second preprint and the journal version impose $\operatorname{ht}(P)>\operatorname{ht}(Q)$ (Gerbner, Keszegh, and Patkós 2017b, Conj. 1.7)(Gerbner, Keszegh, and Patkós 2020, Conj. 1.5, p. 390). Our example satisfies even this restriction. Height counts the elements in a longest chain.



**Theorem 1**. *Fix finite nonempty $P,Q$ with $\operatorname{ht}(P)>\operatorname{ht}(Q)$. Put $q=|Q|$, let $J=J(Q)$ be the number of upper ideals of $Q$, and set $p_v=\Pr(v\in U)$ for $U$ a uniform upper ideal of $Q$. Then $$\operatorname{La}(n,P,Q)=\Theta_{P,Q}\!\left(J^n n^{-q/2}\right).$$ If the $p_v$ take fewer than $\operatorname{ht}(P)$ distinct values, full levels attain this same order. Otherwise every $P$-free union of full levels has $O_{P,Q}(J^n e^{-cn})$ copies, for some $c=c(P,Q)>0$.*



# Counting by upper ideals

An assignment of role sets $X_v\subseteq[n]$ with $X_u\subseteq X_v$ whenever $u<_Qv$, initially allowing coincident sets, is equivalent to an arbitrary list of $n$ upper ideals of $Q$. The ideal of coordinate $i$ is $\{v:i\in X_v\}$. We count assignments by multiplying probabilities under independent uniform ideals by $J^n$. Passing from injective assignments to image subfamilies costs at most a factor $q!$.

#### Upper bound.

A $P$-free family contains no chain of $|P|$ sets, since $P$ maps into such a chain by a linear extension. It therefore partitions into at most $|P|-1$ antichains by longest-chain height. Reveal the subsets $X_v$ one role at a time. For the next role $v$, its strict upper cone and that cone with $v$ added are both ideals. They have the same bit pattern on previously revealed roles. The set of coordinates with this particular pattern has unconditionally binomial size of parameter at least $2/J$, and except with exponentially small probability has size $m\ge n/J$.

Conditional on the earlier subsets, all coordinates remain independent. On these $m$ coordinates the $v$ bits have a common parameter $\theta\in(0,1)$, since the two specified ideals give both possibilities. Conditioning also on the other $v$ bits, each antichain restricts the $m$ active bits to an antichain. The LYM inequality bounds its $\theta$-biased measure by $$\max_j \binom mj\theta^j(1-\theta)^{m-j}=O_{\theta}(m^{-1/2}).$$ Thus the probability of satisfying the first $i$ membership conditions is at most $O(n^{-1/2})$ times that for the first $i-1$, plus an exponentially small term. The bad pattern count is bounded unconditionally, not conditional on the earlier membership events. Iterating over all $q$ roles proves the upper bound.

#### Lower bound.

Reserve one marker coordinate per role. Partition the markers by the heights $\phi(v)$ of the longest chains ending at $v$. The marker of role $v$ consists of all marker coordinates of lower heights and just its own coordinate at height $\phi(v)$. Markers of distinct roles at the same height are incomparable; $u<_Qv$ implies strict inclusion of their markers.

On the other $N=n-q$ coordinates, take independent uniform upper ideals. By Chebyshev and a union bound, with probability at least $1/2$ all role sizes are within $C_Q\sqrt N$ of their means. Some one vector of sizes $(k_v)_{v\in Q}$ therefore has probability $\Omega_Q(N^{-q/2})$. For each role include all sets with its marker and exactly $k_v$ unmarked coordinates. Within one marker label this is an antichain; distinct labels at the same height also give incomparable sets. The resulting family is the union of $\operatorname{ht}(Q)$ antichains and is $P$-free. Every assignment with the prescribed size vector gives an injective embedding, since markers distinguish the roles. The constant marker cost and the factor $q!$ do not change the order.

# Full levels

Write $h=\operatorname{ht}(P)$. Suppose first that there are at least $h$ distinct marginals. Choose disjoint small windows around them, each strictly inside $(0,1)$. If all role ranks of an embedding fall in the respective scaled windows, the pure family contains $h$ interior levels separated by gaps proportional to $n$. Such levels contain $P$: reserve one marker per vertex of $P$, using the same marker construction grouped by height. At height $j$ use the marker for each vertex together with a common filler on the unmarked coordinates. Choose these fillers nested, of sizes equal to the selected ranks minus the marker cardinalities at those heights. Their sizes are permissible and increasing for large $n$, since the level gaps and the distances from the endpoints grow linearly whereas markers cost only $|P|$. This embeds $P$. Thus in a $P$-free pure family at least one role size deviates from its mean by a fixed positive multiple of $n$; Hoeffding’s inequality proves exponential loss.

If there are fewer than $h$ distinct marginals, instead choose the levels $\{\lfloor np_v\rfloor:v\in Q\}$. They are $P$-free. For a strict comparison $u<_Q v$, $p_u<p_v$ since an upper ideal can contain $v$ without $u$. For the desired joint role-size vector, the lattice local central limit theorem gives probability $\Theta(n^{-q/2})$. In fact the support differences include each coordinate vector, by the two upper cones already used. Thus the covariance is positive definite and the lattice is aperiodic on $\mathbb Z^q$. In Fourier inversion the centered characteristic function has a quadratic expansion at zero and modulus bounded strictly below one away from zero. Scaling frequencies by $n^{-1/2}$ gives the Gaussian density approximation with error $o(n^{-q/2})$ uniformly over the target vector, since the oscillatory target factor has modulus one. Collisions of distinct role sets are exponentially unlikely, because some upper ideal distinguishes every particular pair. This proves the claimed matching order, not asymptotic equality, for full levels.

# The four-element $N$

Let $P=P_3$ and let $Q=N$ have comparisons $a<c,b<c,b<d$, as in (Gerbner, Keszegh, and Patkós 2020, Thm. 1.7(c)). The eight upper ideals are empty, $\{c\}$, $\{a,c\}$, $\{d\}$, $\{c,d\}$, $\{a,c,d\}$, $\{b,c,d\}$, and full. In order $a,b,c,d$, their uniform marginals are $3/8,1/4,3/4,5/8$. The unrestricted maximum is $\Theta(8^n/n^2)$; a pure family loses exponentially since all four marginals differ. This refutes the original conjecture and its height-restricted revision.

There is also an exact pure-level asymptotic. Let $t\in(0,1)$ solve $t^3+t^2=1$ and weight each upper ideal by $t^{1_a-1_b+1_c-1_d}$, where $1_v$ indicates membership. The normalization is $$Z=3+2t+t^2+2/t<8.$$ At $t=1$ the expression equals 8; it is strictly convex in $t>0$ and has its minimum at the displayed root. Under the normalized law both differences of the displayed pairs have mean zero, since their unnormalized expectations are $t+t^2-t^{-1}=0$. Let $\Sigma$ be the covariance of the four ideal indicators.

A pure $P_3$-free family has at most two ranks, and any $N$-copy places both $a,b$ at the lower rank $i$, and $c,d$ at the upper rank $j$. On the event of those ranks the unnormalized weight of every ideal list is 1. Thus the labeled assignment count is $Z^n$ times the tilted probability of the vector $(i,i,j,j)$. The uniform local limit estimate from above bounds the maximum of these probabilities by $(1+o(1))(2\pi n)^{-2}(\det\Sigma)^{-1/2}$. Rounding the two common means times $n$ attains this bound. The means of the upper pair exceed those of the lower pair because the tilted ideal law has full support.

At these ranks all collisions and the only possible extra lower-to-upper relation, $X_a\subseteq X_d$, have exponentially small tilted probability; some ideal distinguishes each pair, and $\{a,c\}$ prevents that extra relation. The remaining embeddings are induced $N$’s with trivial automorphism group, so the resulting maximum number of image subfamilies over pure levels is $$(1+o(1))\frac{Z^n}{(2\pi n)^2\sqrt{\det\Sigma}} .$$ The lower exponential base for pure levels was already obtained in (Gerbner, Keszegh, and Patkós 2020, Thm. 1.7(c)); its upper-level proportion equals $(1+t)/(1+2t)$. That work left the unrestricted rate between the pure-level base and 8. The counted-chain special case of the general order is covered by (Gerbner et al. 2018). No leading constant for the unrestricted maximum is asserted here.

# AI Usage

OpenAI Dot developed the role-marker construction and the conditional LYM bound on independent upper-ideal rows, and derived the marginal criterion and the tilted local-limit calculation for $N$.

# AI Reviewers

A separate OpenAI Dot review checked both original conjecture versions, the conditional antichain bound, the marker constructions including widely separated full levels, and the tilted $N$ proof.





Gerbner, Dániel, Balázs Keszegh, and Balázs Patkós. 2017a. “Generalized Forbidden Subposet Problems.” arXiv:1701.05030v1. <https://arxiv.org/abs/1701.05030v1>.





———. 2017b. “Generalized Forbidden Subposet Problems.” arXiv:1701.05030v2. <https://arxiv.org/abs/1701.05030v2>.





———. 2020. “Generalized Forbidden Subposet Problems.” *Order* 37: 389–410. <https://doi.org/10.1007/s11083-019-09511-5>.





Gerbner, Dániel, Abhishek Methuku, Dániel T. Nagy, Balázs Patkós, and Máté Vizer. 2018. “On the Number of Containments in $P$-Free Families.” arXiv:1804.01606. <https://arxiv.org/abs/1804.01606>.




