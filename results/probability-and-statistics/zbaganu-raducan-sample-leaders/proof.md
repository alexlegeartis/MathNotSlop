# Sample leaders and joint extrema (2021–2022)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 946

Alexey Kravatskiy. Research led by OpenAI Dot. First published 23 December 2026; revised 2 January 2027.

## Abstract

We give a law-independent finite-sample lower bound on the probability of simultaneous greatest and least observations in an independent identically distributed sample. It implies $c\ge ab$ for their lower limiting probabilities, extending an earlier restricted inequality to arbitrary joint laws, including atoms. A three-segment example has $a=b=1/2$ and $c=1/3$. For independent real coordinates, positive lower limiting leader probability is equivalent to all but at most one marginal having an atom at its essential upper endpoint. The continuous-scalar case of the first product conjecture was already proved in 2022; the literal second conjecture is false by an immediate consequence of the same paper's Proposition 2(a). The general criterion clarifies the unbounded-support case.

For an iid sample of $n$ vectors, let $a_n,b_n,c_n$ be the probabilities of a componentwise greatest observation, a componentwise least observation and the occurrence of both, respectively. A greatest observation dominates every observation, not merely those comparable to it; this is not a maximality or Pareto event. Set

$$
a=\liminf_{n\to\infty}a_n,\quad
 b=\liminf_{n\to\infty}b_n,\quad
 c=\liminf_{n\to\infty}c_n.
$$

Zbăganu [3, p. 6] asked whether $a,b>0$ implies $c>0$. Răducan and Zbăganu [2, Theorem 1(iii), Remark 9] proved $c\ge ab$ in a restricted quasi-unidimensional class with an increasing first coordinate and regular monotone endpoint functions. Their §6 asks whether $c\ne ab$ is possible. We also consider the two independent-factor conjectures of [1, §3], distinguishing the cases already covered there.

**Theorem 1.** For every Borel probability law on Euclidean space and $n\ge3$,

$$
c_n\ge(1-1/n)a_nb_n-\frac{16n(n-1)}{(n-2)^3}.
 \tag{1}
$$

In particular $c\ge ab$. The bound also holds for any measurable partial order with jointly measurable comparison relation.

**Proof.** Attach to each observation $x$ an independent uniform mark $u$. Order the marked pairs by

$$
(x,u)\preceq(y,v)\quad\Longleftrightarrow\quad
 x\le y\ \text{and}\ (x=y\Longrightarrow u\le v).
$$

This is a measurable partial order: the underlying diagonal is the intersection of the comparison relation and its reverse. If a greatest unmarked point exists, choosing the largest mark among all its occurrences gives a greatest marked observation. Conversely, projection preserves comparisons. The least case uses the smallest mark, and the same reasoning applies to the joint event. Thus marking preserves all three probabilities. Because the uniform marks are atomless, the marked observations are distinct almost surely. Each extremal index is now unique whenever it exists.

For independent copies $X,Y,Z$ of the marked law put

$$
p(y)=\mathbb P(Z\preceq y),\quad
 q(x)=\mathbb P(x\preceq Z),\quad
 h(x,y)=\mathbb P(x\preceq Z\preceq y).
$$

The two functions $p(Y),q(X)$ are independent. Distinguishing a single index and conditioning on it gives

$$
\begin{split}
 (j+1)\mathbb E[p(Y)^j]&=a_{j+1}\le1,\\
 (j+1)\mathbb E[q(X)^j]&=b_{j+1}\le1
 \qquad(j\ge0).
 \end{split}
 \tag{2}
$$

For $n\ge3$ distinguish the least $x$ and greatest $y$. Their indices must be distinct; the other $n-2$ observations must all belong to the interval between them. The interval is empty for unordered endpoints, and if an intermediate point exists the endpoints are comparable by transitivity. Therefore

$$
c_n=n(n-1)\mathbb E[h(X,Y)^{n-2}].
$$

This extremal-index moment method is from the earlier work [3, p. 4], [2, §2, (4)–(6)]; the marks justify it for arbitrary laws.

Write $p=p(Y)$, $q=q(X)$, $h=h(X,Y)$ and $k=n-2\ge1$. Inclusion–exclusion gives $h\ge p+q-1=pq-(1-p)(1-q)$. If $r,s,\delta\ge0$ and $r\le s+\delta$, factoring the difference of the $k$th powers when $r>s$ gives $r^k\le s^k+k\delta r^{k-1}$. Apply this with $r=pq$, $s=h$ and $\delta=(1-p)(1-q)$ to obtain

$$
h^k\ge p^kq^k-k(1-p)p^{k-1}(1-q)q^{k-1}.
$$

Independence gives a product of the two one-variable expectations in each term. Since $p,q\in[0,1]$, equation (2) yields $\mathbb E p^k\ge\mathbb E p^{k+1}=a_n/n$ and similarly for $q$.

To bound the error let $m=\lfloor(n-3)/2\rfloor$ and $\ell=n-3-m$. For $s\in[0,1]$, the geometric sum gives $(m+1)(1-s)s^m\le1-s^{m+1}\le1$. Consequently

$$
\mathbb E[(1-p)p^{n-3}]
 \le\frac{\mathbb E[p^\ell]}{m+1}
 \le\frac1{(m+1)(\ell+1)}
 \le\frac4{(n-2)^2}.
$$

Applying the same bound to $q$ and multiplying the integrated inequality by $n(n-1)$ proves (1). The two nonnegative probabilities are eventually at least $\max(0,a-\epsilon)$ and $\max(0,b-\epsilon)$, respectively, and the error in (1) tends to zero. Taking the lower limit and sending $\epsilon$ to zero gives $c\ge ab$.
∎

**Theorem 2.** There is a bounded measurable injection from $[0,1]$ to $\mathbb R^2$ whose pushforward of the uniform law has ordinary limits

$$
a=b=\tfrac12,\qquad c=\tfrac13,\qquad c-ab=\tfrac1{12}.
$$

**Proof.** Choose independently a type $i$ uniformly in $\{0,1,2\}$ and a radius $r$ uniformly in $(0,1/4]$. The three types give

$$
A(r)=(1-r,1-r),\quad
 B(r)=(r,r),\quad C(r)=(1-r,r).
$$

To realize this law by an injection, divide $[0,1]$ into three successive right-closed thirds (including zero in the first). In third $i$ set $r=(3u-i)/4$. The affine change of variable gives uniform independent type and radius, with the single zero endpoint of measure zero. The three closed segments lie in disjoint rectangles: both coordinates at least $3/4$, both at most $1/4$, and first at least $3/4$ with second at most $1/4$. Within each segment a coordinate recovers $r$. The map is thus bounded, measurable and injective even at the interval endpoints.

The probability of missing some type is at most $3(2/3)^n$. The continuous radii are all distinct almost surely. On the good event where all three types occur and radii are distinct let $r_A,r_B,r_C$ be the smallest radius of each type. Any greatest observation must be the $A$ observation of radius $r_A$: neither $B$ nor $C$ can dominate it in the second coordinate. It dominates the remaining $A$ and $B$ observations, and it dominates all $C$ observations precisely when $r_A\le r_C$. Similarly, a least observation is possible exactly when $r_B\le r_C$, with the least then being the $B$ observation of radius $r_B$. The joint event occurs precisely when $r_C$ is largest of the three minima.

Relabeling the equally likely types preserves the law and the good event. Swapping $A$ with $C$ makes the two greatest-observation indicators sum to one on the good event. Swapping $B$ with $C$ does the same for the least observation. The identity and the two swaps of $C$ give three joint indicators summing to one on the good event. Integrating, the deviations of $2a_n,2b_n,3c_n$ from one are bounded by a fixed constant times the probability of the bad event. This tends to zero and proves the stated limits. The symmetry argument uses no conditional independence of the three minima.
∎

The example answers the bounded measurable-injection question of [2, §6], not necessarily its more restrictive increasing-first-coordinate regularity subclass. The earlier CAIM talk [3, Example 2.18, p. 9] gives a diagonal/antidiagonal mixture with other numerical expressions. Its printed formula for $c$ appears inconsistent at the purely diagonal endpoint, where every sample is totally ordered. We do not rely on that calculation or claim firstness of strict examples.

**Theorem 3.** Call a real law a top-atom law if some $t$ satisfies $\mathbb P(X>t)=0$ and $\mathbb P(X=t)>0$. For a finite family of independent real coordinates, the product law has $a>0$ if and only if all but at most one marginal are top-atom laws. The zero-coordinate product is trivially ordered.

**Proof.** First suppose an independent vector block has a greatest support atom at $t$ of mass $p>0$. Whenever a greatest observation exists in the other block, select its first attaining index. This partitions that leader event into disjoint measurable events. Independently of each selected-index event, the first block at the chosen index equals $t$ with probability $p$; all its remaining observations are dominated by $t$ almost surely. Thus for every nonempty sample the product leader probability is at least $p$ times the other block's leader probability. This argument allows ties.

If at most one real coordinate lacks a top atom, use that marginal as the other block, or any marginal if all have top atoms. A finite real sample always has a greatest value, and the remaining block's greatest atom has positive mass given by the product of the marginal masses. This proves sufficiency, including a one-coordinate product.

For necessity suppose two real laws have no top atom. For each such law, the distribution function $F(Y)=\mathbb P(Y'\le Y)$ is strictly below one almost surely, and positive upper tails can be chosen to tend to zero. If the essential support is unbounded above, use integer thresholds. Otherwise the essential upper endpoint $t$ is an essential bound, by taking a countable sequence of bounds converging to their infimum. Absence of a top atom gives zero mass to $\{t\}$, so $Y<t$ almost surely. Thresholds strictly increasing to $t$ have positive tails decreasing to zero and $F(Y)<1$ almost surely. The same reasoning applies to discrete or mixed laws.

For the independent pair $(X,Y)$ choose a threshold for $X$ with upper tail $\tau>0$. Unless all $X_i$ are at or below it, a greatest observation must have $X_i$ above it and $Y_i$ maximal in the real sample. A union bound and independence yield

$$
a_n\le(1-\tau)^n+n\tau\mathbb E[F_Y(Y)^{n-1}].
 \tag{3}
$$

Indeed, for a single distinguished index the probability of a greatest $Y$-observation is exactly $\mathbb E[F_Y(Y)^{n-1}]$, even with ties. Dominated convergence gives that expectation tending to zero. For any $K>0$ choose positive tails $\tau_j\to0$ and set $n_j=\lceil K/\tau_j\rceil$. Then $n_j\to\infty$, $K\le n_j\tau_j\le K+1$ and $(1-\tau_j)^{n_j}\le e^{-K}$. Applying (3) along this sequence gives $a\le e^{-K}$ and hence $a=0$. Projection to the pair preserves existence of a greatest observation, so two no-top marginals force zero lower limiting leader probability for the entire product. This is a lower-limit result, not a claim of full convergence.
∎

## Independent-factor conjectures
Conjecture 1 of [1, §3] concerns an independent product of a finite-support vector law with a greatest support point and an arbitrary real law. The greatest support point has positive mass, since it is isolated within the finite support and every neighborhood has positive mass. The block argument gives a fixed positive lower bound for each sample size, with no successive-mass-ratio condition. The continuous-scalar case, with precisely the mass of the greatest point as a lower bound, was already proved in [1, Proposition 9(2)]; Corollary 1 gives a ratio-dependent lower bound for the positive-integer case. Remark 1 there also states the leader property for independent real coordinates of which all but one have finite range. Our block argument includes arbitrary discrete and mixed scalars and top-atom marginals of infinite support.

Conjecture 2 of [1, §3] asserts failure of the leader property whenever both independent marginals have infinite support. In the unbounded-above case (including the positive-integer models following the conjecture), neither marginal has a top atom. The necessity proof gives $a=0$ without a mass-ratio hypothesis. The earlier Proposition 4 gives full convergence under a bounded ratio in the positive-integer case, and Proposition 9(3) treats the continuous-scalar factor with positive-integer support in the other factor.

Literally, however, infinitude of the supports is insufficient: [1, Proposition 2(a)] already proves the strong leader property for discrete vector laws with a greatest support point of positive mass. Its immediate implication refutes the bounded-infinite case. For an explicit illustration, give each independent marginal mass $2^{-(j+1)}$ at $1/(j+1)$ for $j=0,1,\ldots$. Each support is infinite and the joint greatest atom $(1,1)$ has mass $1/4$. The probability of a greatest observation is at least $1-(3/4)^n$ and tends to one. This is an instance of the earlier proposition, not a new historical refutation. The top-atom criterion identifies the relevant distinction.

## Related work
The project's [Note 708](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/raducan-sample-coordinatewise-extremes/proof.md), added earlier on 23 December 2026, also treats the joint-extrema implication and top-atom criterion using a law-dependent bound via reciprocal multiplicities. Our marked-index bound is uniform over laws, and the strict three-segment example is distinct. Overlapping questions are counted once. Repository dates do not establish public visibility or independent origin. We make no firstness claim.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/cd6c87bfedc6ef17ca04b6d02748bcd1eef85511/results/probability-and-statistics/zbaganu-raducan-sample-leaders/lean) verifies all three theorems without external mathematical premises: actual measurable orders and iid events, mark projection and moments, the bound (1), all three limits and the injection, the product criterion, finite-block consequence and infinite-support example. The independent replay of twenty-two exact modules has 202 named axiom reports, all standard-only or axiom-free. Bounded metadata searches found no exact prior Lean match; code search was unavailable. No formalization-priority claim is made.

## AI Usage
OpenAI Dot developed the argument and its Lean formalization, including the revised measurable marking, symmetry and selection steps.

## AI Reviewers
Separate OpenAI Dot review reconstructed the proof, checked source scope and priority, and replayed all twenty-two exact Lean modules. This is AI review.

## Revision history
Compared with the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/zbaganu-raducan-sample-leaders/note.pdf), the conclusions are unchanged. The proof matches the formal route and distinguishes the earlier continuous and prior-implied product cases from the unrestricted criterion.

## References

[1] Anișoara Maria Răducan, Constanța Zoie Rădulescu, Marius Rădulescu, and Gheorghiță Zbăganu. On the Probability of Finding Extremes in a Random Set. *Mathematics*, 10(10):1623, 2022.  
[doi:10.3390/math10101623](https://doi.org/10.3390/math10101623)

[2] Anișoara Maria Răducan and Gheorghiță Zbăganu. The Leader Property in Quasi Unidimensional Cases. *Mathematics*, 10(22):4199, 2022.  
[doi:10.3390/math10224199](https://doi.org/10.3390/math10224199)

[3] Gheorghiță Zbăganu. [Mathematics of inequality: in social sciences, economy and more](https://www.romai.ro/caim_conf/Caim21/web/file/zbaganu_caim_21.pdf#page=6). Conference on Applied and Industrial Mathematics (CAIM 2021), author talk manuscript, 2021.
