# The logarithmic threshold for sparse Euclidean tours (2005)

Note 364. Alexey Kravatskiy. Research led by OpenAI Dot. First published 22 December 2026; revised 1 January 2027.

*Abstract.* We prove that the optimal average length of a tour through a diverging number of random points forming a vanishing fraction of the sample approaches the Aldous--Krikun constant precisely when the number of visited points grows faster than the logarithm of the cube volume. For every fixed positive logarithmic multiple we identify the limiting average length by a prior large-deviation rate function of Verges, and obtain the exact logarithmic size constant for the largest tour below any fixed positive subcritical average cost. These results answer Open Problem 5 of Aldous and Krikun (2005) in both Poisson and fixed-size uniform samples.

Fix $d\ge2$. Write $C_V=[0,V^{1/d}]^d$ and let $L(V,m)$ be the minimum length of a closed polygonal cycle through exactly $m$ distinct points of a unit-intensity Poisson process restricted to $C_V$, or $+\infty$ if none exists. In the fixed-size model take exactly $n$ independent uniform points in $C_n$, with $V=n$. For a fixed cost $a>0$, denote by $M_V(a)$ the largest $m$ admitting a cycle of length at most $am$, or zero if none exists.

Aldous and Krikun [\[1, Theorem 2.1, p. 91\]](https://alea.impa.br/articles/v1/01-05.pdf) proved that the minimum rooted path length per point converges to the same constant as the fixed-fraction limit $c(\delta)$ when $\delta\downarrow0$, namely $c_*=c(0+)>0$. In Open Problem 5 (published p. 92) they ask whether the same limit holds for the fixed-size sample with a vanishing visited fraction: 

> Does $L(n,m_n)/m_n$ converge to $c_*$ in probability when $m_n/n\to0$ and $m_n/(\log n)^\alpha\to\infty$ for every finite $\alpha$? [Aldous and Krikun, Open Problem 5, p. 92 (2006), paraphrased](https://alea.impa.br/articles/v1/01-05.pdf#page=4).

For fixed positive $a<c_*$ the authors also ask whether the maximum number of edges in a Poisson tour of mean cost at most $a$ is at most polylogarithmic. Instead of just a polylogarithmic estimate, we will identify the critical logarithmic scale by applying an anchored rate function to a grid of possible anchors.

In each finite configuration, the minimum is attained whenever an admissible $m$-cycle exists, and a positive maximum is attained; otherwise use the conventions above. Indeed, there are only finitely many ordered lists of distinct vertices. For positive $m$, the event $L(V,m)/m\le b$ is precisely existence of an ordered list of $m$ distinct points with cycle length at most $bm$. For $V>1$ and $b>0$, the event $M_V(a)/\log V\ge b$ is existence of a cheap cycle of at least $\lceil b\log V\rceil$ vertices. For $b\le0$ this event holds automatically. The Poisson process is locally finite and simple almost surely, and the fixed-size model is finite with distinct points almost surely. All route events in a bounded window are measurable by conditioning on the finite count and using continuous functions of the locations.

For the unit process on all space, let $P_z(\ell)$ count the maximum number of distinct process points visited by a closed polygonal walk of length at most $\ell$ based at $z$. The anchor need not be a process point. Let $J(0,\zeta)$ be Verges's anchored path rate function and set $I(a)=aJ(0,1/a)$ for $a>0$.

**Theorem 1.** In either model, for $m\to\infty$ and $m=o(V)$ with $m/\log V\to q\in[0,\infty]$ (use $V=n$ in the second model), $L(V,m)/m\to a_q$ in probability, where 

$$
a_0=0,\qquad a_\infty=c_*,\qquad a_q\in(0,c_*),\ I(a_q)=1/q\quad(0<q<\infty).
$$

 The value $a_q$ is unique and $q\log a_q\to-1/d$ as $q\downarrow0$. For fixed $0<a<c_*$ the largest cheap-tour size $M_V(a)$, the largest $m$ admitting a cycle of length at most $am$, satisfies $M_V(a)/\log V\to 1/I(a)$ in probability. Under the hypotheses $m\to\infty$ and $m=o(V)$ alone, convergence of $L(V,m)/m$ to $c_*$ in probability holds if and only if $m/\log V\to\infty$.

*Proof.* The unit marks satisfy the mass-integrability and exponential-moment conditions of Verges [\[4, Theorems 1.4, 1.6 and Proposition 5.2\]](https://arxiv.org/pdf/2503.01484v1). We use the rate function for paths ($G=P$). The underlying count law of large numbers is also given in [\[5, Theorem 1.3, p. 698\]](https://doi.org/10.30757/ALEA.v22-27). Verges counts mass at distinct vertices, and the triangle inequality permits removing massless vertices and repeated occurrences. Thus his anchored closed and open path events are exactly the events represented here by a list of distinct atoms visited from the anchor, with or without a compulsory return. The open count as well as the closed count, divided by the length, converges to the same constant $g$. For open paths, the event of at least $m$ distinct atoms at length $am$ is the event $T_m\le am$, where $T_m$ is Aldous--Krikun's rooted path minimum. Aldous and Krikun [\[1, Theorem 2.1(b,e), p. 91\]](https://alea.impa.br/articles/v1/01-05.pdf) give $T_m/m\to c_*>0$ in probability. Verges's count limit says that the open event tends to zero if $ag<1$ and to one if $ag>1$. Comparing these thresholds forces $g=1/c_*$ (positivity follows by comparing any $a>c_*$ if $g=0$; if thresholds differ, choose $a$ strictly between them). Verges's Proposition 5.2, with speed equal to the real length $\ell$ (rather than the $n$ printed in (1.22)), at coincident endpoints with length $am$ and threshold $m$ now gives 

$$
p_m(a):=\Pr(P_0(am)\ge m)=\exp[-m(I(a)+o(1))].\tag{1}
$$

 Extend $J(0,\cdot)$ by zero at the origin. It is finite, continuous, convex, zero on $[0,g]$ and positive above $g$. Consequently $I$ is continuous for $a>0$, has $I(c_*)=0$, and is strictly decreasing on $(0,c_*)$. Indeed, if $0<a<b<c_*$ and $x=1/a>y=1/b>g$, convexity between $g$ and $x$ gives 

$$
\frac{J(0,y)}y\le\frac{y-g}{y(x-g)}J(0,x)<\frac{J(0,x)}x.
$$



We also need the small-cost growth. The factorial-moment formula for distinct ordered Poisson atoms [\[2, Corollary 4.10\]](https://doi.org/10.1017/9781316104477) yields the ordered-tuple first-moment bound of Aldous and Krikun [\[1, §3.3, pp. 97--98\]](https://alea.impa.br/articles/v1/01-05.pdf). For each open path of length at most $am$, its indicator is bounded by $e^{\theta(am-\text{length})}$ for $\theta>0$. Integrating over the ordered tuples and successively changing to displacement variables therefore gives 

$$
p_m(a)\le\left(e^{\theta a}\int_{\mathbb R^d}e^{-\theta |y|}dy\right)^m=(e^{\theta a}C_d\theta^{-d})^m.
$$

 The integral equals $C_d\theta^{-d}$ by rescaling $y$; the radial evaluation on p. 98 of [\[1\]](https://alea.impa.br/articles/v1/01-05.pdf) prints the exponent $d-1$. Taking $\theta=d/a$ gives $p_m(a)\le(K_da^d)^m$. For a lower bound place $m$ disjoint balls of radius $a/32$ at $(ja/8)e_1$, $1\le j\le m$. If every ball contains a point, select one in each and visit the points in order, then return to the origin. Each forward step is at most $a/4$, also the first, and the final distance is no more than the sum of forward steps, so the closed walk has length below $am$. The balls are disjoint, and the exact void probability is $e^{-v_d(a/32)^d}$ for each ball, where $v_d>0$ is the unit-ball volume. The Poisson count and restriction laws [\[2, Definition 3.1 and Theorem 5.2\]](https://doi.org/10.1017/9781316104477) therefore give 

$$
(1-e^{-v_d(a/32)^d})^m\le p_m(a)\le(K_da^d)^m.
$$

 Taking logarithms, dividing by $m$, and using (1) yields $-\log(K_da^d)\le I(a)\le-\log(1-e^{-v_d(a/32)^d})$. For $0<t\le1$, $t/2\le1-e^{-t}\le t$; in particular this follows from $e^t\ge1+t$ for the lower bound. Thus $I(a)=d\log(1/a)+O(1)$ as $a\downarrow0$. The endpoint limits and strict decrease give the unique root, and $a_q\downarrow0$ as $q\downarrow0$. Substituting $I(a_q)=1/q$ gives $q\log a_q\to-1/d$.

Let $s=V^{1/d}$. For a cycle with length at most $am$, choose one vertex $x$, round its coordinates down to the integer lattice, and let $z$ be that lattice site. For $s\ge1$ there are at most $2^d V$ possible $z$, with $|x-z|\le\sqrt d$. Adding the two anchor connections has total length cost at most $2\sqrt d$, and the walk returns to its anchor. Therefore for $a<b$ and $m$ sufficiently large that $am+2\sqrt d\le bm$, stationarity and the finite union bound give 

$$
\Pr(L(V,m)\le am)\le 2^d V p_m(b).\tag{2}
$$



Conversely, any closed walk of length $am$ based at $z$ lies in $\overline B(z,am/2)$: the two portions between $z$ and a vertex each have length at least its distance from $z$. Take $r=am/2$. When $s\ge4r$, use centers at distances $r+3rj$ from the coordinate faces, with $0\le j\le\lfloor(s-2r)/(3r)\rfloor$. The closed balls of radius $r$ lie in $C_V$ and are pairwise disjoint; their number is at least $(s/(6r))^d=V/(3am)^d$. The event that an admissible anchored walk visits at least $m$ points depends only on the process inside its ball by localization. These events are independent, with probability $p_m(a)$ each. Any success gives a cycle through exactly $m$ of the points after deleting unnecessary vertices and the anchor, by the triangle inequality. Hence 

$$
\Pr(L(V,m)>am)\le(1-p_m(a))^{\#\text{balls}}\le\exp[-V(3am)^{-d}p_m(a)].\tag{3}
$$



For $m/\log V\to q$ with $0<q<\infty$, if $a<a_q$, choose $a<b<a_q$ with $b>0$. Then select $u$ strictly between $1/q$ and $I(b)$. Equation (1) gives $p_m(b)\le e^{-um}$ eventually, and $\log V-um\to-\infty$; (2) tends to zero. If $a>a_q$, choose $a_q<b<\min(a,c_*)$ and $I(b)<u<t<1/q$. Equation (1) gives $p_m(b)\ge e^{-um}$ eventually. Since $m=O(\log V)$, the packing condition holds; $\log V-um-d\log m\to+\infty$ because $\log m/m\to0$. Equation (3) at $b$ gives success probability tending to one, hence also at $a$. If $q=0$, $\log V/m\to\infty$ and the same packing argument works for every fixed positive $a$ by choosing any $u>I(a)$. Negative costs are impossible. If $q=\infty$, $\log V/m\to0$ and (2) tends to zero for every $a<c_*$ by choosing a positive $b$ between $a$ and $c_*$.

For the remaining upper bound when $q=\infty$, fix $a>c_*$. Choose $0<\delta<1$, $\eta>0$ and $b<a$ with $(1+\eta)^{1/d}c(\delta)<b$ (possible by the limit of $c(\delta)$). Set $r=\lceil m/\delta\rceil$, $k=\lceil\delta r\rceil$ and take a subcube of volume $(1+\eta)r$; it fits for large $V$ since $r=O(m)=o(V)$. The Poisson count has mean and variance $(1+\eta)r$, so the probability of fewer than $r$ points is at most $(1+\eta)/(\eta^2 r)\to0$. Conditional on a sufficient count, choose $r$ points uniformly without replacement, on an independent random extension if necessary; their joint law is that of $r$ iid uniform points in this subcube [\[2, Proposition 3.8\]](https://doi.org/10.1017/9781316104477). Theorem 2.1(a) of [\[1\]](https://alea.impa.br/articles/v1/01-05.pdf) and linear spatial scaling give a cycle of length at most $bk$ with probability tending to one, conditionally on the sufficient count. Because $k\ge m$ and $k/m\to1$, for large $m$ shortcutting that cycle to its first $m$ vertices yields length at most $bk\le am$. Combining the count and conditional probabilities completes the upper bound. The probability cuts at all thresholds on either side of $a_q$ establish convergence in probability of the minimum average cost (the cost is $+\infty$ only when there is no admissible cycle).

For the largest cheap tour, fix $a\in(0,c_*)$. If $b>1/I(a)$, choose $a'>a$ with $I(a')>1/b$ and $1/b<u<I(a')$ by continuity. For $M=\lfloor b\log V\rfloor$, apply (2) to every integer $m\ge M$, once $M$ is sufficiently large, and sum the resulting geometric series: 

$$
\Pr(M_V(a)\ge M)\le 2^d V\sum_{j\ge0}e^{-u(M+j)}=\frac{2^d V e^{-uM}}{1-e^{-u}}\to0.
$$

 If $0<b<1/I(a)$, put $m=\lfloor b\log V\rfloor$. Equation (3) at $a$ gives a cycle with that size with probability tending to one, since $\log V/m\to1/b>I(a)$. These bounds with floors imply the exact ratio cuts with ceilings. For the upper tail use $\lfloor b\log V\rfloor\le\lceil b\log V\rceil$. For the lower tail take $b<b' <1/I(a)$ with $b>0$; eventually $\lceil b\log V\rceil\le\lfloor b'\log V\rfloor$ since $(b'-b)\log V\to\infty$. Nonpositive lower thresholds hold automatically. This proves the claimed limit for $M_V(a)$ without any assumption that shortcuts preserve average cost.

**Fixed-size samples.**

In the cube $C_n$, take iid uniform locations and independent Poisson totals $N_-$ and $N_+$ of means $\lambda_-n$ and $\lambda_+n$, where $\lambda_\pm=1\pm n^{-1/4}$. The first $N_-$ and $N_+$ locations give the two Poisson configurations of intensity $\lambda_\pm$, while the first $n$ locations give the binomial sample [\[2, Propositions 3.5 and 3.8\]](https://doi.org/10.1017/9781316104477). Except with probability bounded by the two Chebyshev errors $\lambda_\pm n/(n-\lambda_\pm n)^2=O(n^{-1/2})$, $N_-\le n\le N_+$. Increasing events concerning existence of a tour with a fixed size and cost, or existence of a cheap cycle of at least a given size, are sandwiched between the respective Poisson configurations with this additive probability error.

By the Poisson mapping theorem [\[2, Theorem 5.1\]](https://doi.org/10.1017/9781316104477), multiplication of coordinates by $k_\pm=\lambda_\pm^{1/d}$ gives unit-rate processes in cubes of volumes $V_\pm=\lambda_\pm n$, and multiplies all edge lengths by $k_\pm$. Thus the scaled probabilities use costs $k_\pm a$, where $k_\pm\to1$, and $\log V_\pm/\log n\to1$, $V_\pm/n\to1$. Every relevant ratio of $m_n$ is preserved. Given a cut strictly below the Poisson limit, compare the cost in the larger Poisson sample to any intermediate fixed cost still below the limit; the upper probability tends to zero. For a cut strictly above use the smaller sample and an intermediate fixed cost above the limit, giving probability tending to one. For the maximum-size limit, compare costs $a$ with nearby costs $a'$ on the corresponding side, and use continuity of $I$ and $\log V_\pm/\log n\to1$ to choose a strict intermediate logarithmic size multiplier. The same monotone sandwich applies to the actual count event (including when larger cheap cycles exist but their shortcuts are not cheap). This proves both asserted limits in the fixed-size model. The original growth condition implies the superlogarithmic condition by taking $\alpha=1$ (and $m\to\infty$ by $\alpha=0$). More generally, if $m\to\infty$ and $m\le B\log V$ eventually for some $B>0$, then $m/s\to0$ and $\log V/m\ge1/B$ eventually. Choose $a\in(0,c_*)$ with $I(a)=1/(2B)$. The lower packing estimate (3) and its exponential-rate argument then give a tour of average cost at most $a$ with probability tending to one, even if $m/\log V$ has no limit. In the fixed-size model the smaller Poisson volume has $\log V_-\sim\log n$, so use the same argument with $2B$ in that Poisson sample, then compare to a fixed intermediate cost between the resulting $a$ and $c_*$ by the monotone coupling. Thus if $m/\log V$ does not tend to infinity, some subsequence has bounded ratio; its upper-cost cut below $c_*$ tends to one. This contradicts convergence to $c_*$ in probability and proves necessity. $\square$

## Related work and scope

The earlier rooted and fixed-fraction limit theorems identify $c_*$; the anchored rate function is due to Verges. We use neither a variance conjecture nor strict monotonicity at positive densities. A later manuscript by Blake Stone [\[3\]](https://github.com/blakestone-x/math/tree/148109a208886d46b8925d31c63c4e98a62a4059/Papers/Aldous-Krikun-OpenProblem5-Sharp-Logarithmic-Sparse-Euclidean-Tours-20261226), recorded on 26 December 2026, obtains stronger almost-sure superlogarithmic and sublogarithmic conclusions and logarithmic-order estimates by self-bounding concentration, including bounded sublogarithmic sizes. It expressly does not identify the fixed logarithmic window or the leading maximum-size constant. The present note's first recorded version of 22 December instead gives those exact constants via the rate function. These recorded dates and proof scopes imply no claim about dependence or independence of the works.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/145c7967c84536296894dd49d38af90c3484dc00/results/probability-and-statistics/aldous-krikun-log-tour-window/lean) verifies the Euclidean list-based path and cycle geometry, finite-configuration extrema, localization and grid estimates, small-cost bounds, strict rate and window limits, Poissonization inequalities, both probability-cut convergence statements and the sharp necessity of superlogarithmic growth. The eight explicit input packages, recording previously established results, are: measurability, stationarity and independent Poisson restrictions; the factorial-moment and void-probability bounds; the Aldous--Krikun rooted limit; the Verges rate and count limits; the uniform sample probability and scaling laws; the Aldous--Krikun fixed-fraction limit; the conditional uniform subconfiguration law with its count estimate; and the scaled Poisson/fixed-size coupling with its count estimate. The classical point-process laws are supplied by [\[2, Propositions 3.5, 3.8, Corollary 4.10, Theorems 5.1--5.2\]](https://doi.org/10.1017/9781316104477); the limit inputs are cited at their use above. The proof uses the ordinary measurable configuration model through these supplied laws, not an internally constructed Poisson point process.

Separate earlier Lean work in *Stat-Lean* verifies the Poisson [mapping](https://github.com/StatLean/Stat-Lean/blob/3eeb8ffcf12c7d24fec3c4578654f8bc0b476c90/StatLean/TimeSeries/PointProcess/Poisson/Mapping.lean#L54) and [independent restriction](https://github.com/StatLean/Stat-Lean/blob/3eeb8ffcf12c7d24fec3c4578654f8bc0b476c90/StatLean/TimeSeries/PointProcess/Poisson/Mapping.lean#L152) laws, [mixed-binomial and conditional sampling](https://github.com/StatLean/Stat-Lean/blob/3eeb8ffcf12c7d24fec3c4578654f8bc0b476c90/StatLean/TimeSeries/PointProcess/Poisson/Existence.lean#L263) laws and [count moments](https://github.com/StatLean/Stat-Lean/blob/3eeb8ffcf12c7d24fec3c4578654f8bc0b476c90/StatLean/TimeSeries/PointProcess/Poisson/Moments.lean#L232). These are ingredients on a different interface and are not imported here. All 31 modules were independently replayed successfully; the 40 reported declarations use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the anchored large-deviation argument, revised the mathematical exposition and implemented the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior work and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

The revision matches the formal proof, explicitly states the diverging-size and fixed-subcritical-cost hypotheses, and proves necessity of superlogarithmic growth even for oscillating size ratios. It also details the classical probabilistic inputs and the exact rate-function source. See the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/e87dd4b4ef5fc4dafec8fa65afea7a3fcfa3f9ad/results/probability-and-statistics/aldous-krikun-log-tour-window/note.pdf).

## References

1. David J. Aldous and Maxim Krikun. *Percolating Paths through Random Points*. ALEA 1:89–109, 2006. [arXiv:math/0509492v1](https://arxiv.org/abs/math/0509492v1)
2. Günter Last and Mathew Penrose. *Lectures on the Poisson Process*. Cambridge University Press, 2017. [DOI:10.1017/9781316104477](https://doi.org/10.1017/9781316104477)
3. Blake Stone. [*The Sharp Logarithmic Scale of Sparse Euclidean Tours: An Answer to Aldous–Krikun Open Problem 5*](https://github.com/blakestone-x/math/tree/148109a208886d46b8925d31c63c4e98a62a4059/Papers/Aldous-Krikun-OpenProblem5-Sharp-Logarithmic-Sparse-Euclidean-Tours-20261226). 2026.
4. Julien Verges. *Concentration Inequalities and Large Deviations for Continuous Greedy Animals and Paths*. 2025. [arXiv:2503.01484v1](https://arxiv.org/abs/2503.01484v1)
5. Julien Verges. *Law of Large Numbers for Greedy Animals and Paths in a Poissonian Environment*. ALEA 22:695–709, 2025. [DOI:10.30757/ALEA.v22-27](https://doi.org/10.30757/ALEA.v22-27) [arXiv:2409.14773v1](https://arxiv.org/abs/2409.14773v1)
