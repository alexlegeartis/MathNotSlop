# Indecomposable Infinite-Fold Covers by Unit Balls (2007/2009)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 30 December 2026; revised 31 December 2026

## Abstract
For every $n\ge4$ we construct a countable family of distinct closed unit balls covering every point of $\mathbb R^n$ infinitely often that admits no partition into two covers. The construction realizes a rooted-tree obstruction by balls tangent to one line and meeting a second, skew line in prescribed intervals. A countable set of additional balls covers the complement of the witness set without changing its incidences. This gives a negative answer to Problem 8.6(2) of Márton Elekes, Tamás Mátrai and Lajos Soukup.


## The question
An $\omega$-fold cover is a family of sets covering every point infinitely often. Two disjoint subcovers need not exhaust the family, but they can always be extended to a partition into two covers by assigning unused members to the first subcover. Neither subcover is required to cover every point infinitely often.

In their [draft of 27 December 2007](https://www.renyi.hu/~emarci/fold.pdf#page=24), p. 24, and subsequently in the 2009 preprint and 2011 article ([Elekes–Mátrai–Soukup (2011)](https://doi.org/10.4064/fm212-2-1); Problem 8.6(2), p. 126), Elekes, Mátrai and Soukup ask (extracting the second clause):
> “Is it true that every $\omega$-fold cover of $\mathbb R^n$ … by translates of the unit ball can be decomposed into two disjoint subcovers?”
The published introduction ([Elekes–Mátrai–Soukup (2011)](https://doi.org/10.4064/fm212-2-1); p. 96) excludes open covers, so we consider closed Euclidean balls. We refute the universal assertion in every dimension at least four, using no repeated balls.

**Theorem.**
For every integer $n\ge4$ there is a countable family of distinct closed unit balls forming an $\omega$-fold cover of $\mathbb R^n$ with no two disjoint subcovers.


*Proof.*
The idea is to encode a countably branching tree on two lines. One line has a point for each node; the other contains points representing branches. If a red-blue colouring covers every node point in both colours, we can follow red children forever. The corresponding branch point is then covered only in red. A fourth coordinate allows us to complete the resulting family to a cover of the entire space without changing the incidences on these witness points.


### Two-line spherical realization.

Use the first four Euclidean coordinates with the others zero. Put $p_t=(0,0,t,0)$ and $q_x=(x,1,0,0)$, and denote their lines by $L_0,L_1$. For $|t|,|u|,r\le1/8$ with $r\ge0$, set
$$
 v=\frac{1+r^2-u^2+t^2}{2},\qquad
 h=\sqrt{1-u^2-v^2},\qquad c=(u,v,t,h).
$$
Since $0\le v\le33/64$ and $u^2\le1/64$, the square root is real and positive. The squared distances satisfy
$$
 \|c-p_s\|^2=1+(t-s)^2,\qquad
 \|c-q_x\|^2=1-r^2+(x-u)^2.
\tag{1}
$$
Thus the closed unit ball about $c$ meets $L_0$ exactly in $p_t$, and $L_1$ exactly in $\{q_x:|x-u|\le r\}$. This works in all dimensions $n\ge4$.

### Binary intervals and the tree.

For each finite binary word $w$, define a closed interval $J_w=[a_w,a_w+\ell_w]$. Start with $J_\varnothing=[-1/16,1/16]$, and take the left third of the parent's interval when appending $0$, the right third when appending $1$. Thus
$$
 \ell_w=\tfrac18\,3^{-|w|}.
$$
The two child intervals are disjoint, and descendant intervals are nested. Consequently, if two intervals contain a common point, their words are comparable by prefix: at the first differing bit they would otherwise be disjoint children.

Call a word valid if it is empty or ends in $1$. Use the empty word as the root of a countably branching tree, and for each valid word $s$ let its children be the words
$$
 \operatorname{ch}(s,i)=s0^i1,\qquad i\ge0,
$$
where $0^i$ denotes a string of $i$ zeros. Every nonempty valid word has a unique such representation: strip its last $1$, then strip the trailing zeros. Let $N(w)$ be the number of $1$'s in $w$. Each tree child increases $N$ by one. Two comparable valid words of equal $N$ must coincide, because a nonempty extension of a valid word that is itself valid ends in $1$. Every word is obtained from a unique valid prefix by appending zeros, without changing its count $N$ or its left endpoint.

Let
$$
\begin{aligned}
 K&=\bigcap_{m\ge0}\ \bigcup_{|w|=m}J_w,\\
 B&=\{x\in\mathbb R:\text{for every }k\ge0\text{ there is }w\text{ with }N(w)\ge k,\ x\in J_w\}.
\end{aligned}
$$
The set $K$ is compact, as an intersection of closed finite unions contained in the compact root interval. Also $B\subseteq K$: a word with $N(w)\ge m$ has length at least $m$ and its length-$m$ prefix contains the same point.

Every $x\in K\setminus B$ is the left endpoint of some $J_s$. Indeed the counts $N(w)$ of words with $x\in J_w$ are bounded integers, so choose a word of maximal count and strip its trailing zeros to a valid word $s$. For each $m\ge|s|$, a word of length $m$ whose interval contains $x$ extends $s$ by comparability. Its suffix contains no $1$, since the count was maximal. Therefore its left endpoint is $a_s$, and $a_s\le x\le a_s+\tfrac18 3^{-m}$ for every such $m$. Letting $m\to\infty$ yields $x=a_s$. There are only countably many possible left endpoints.

### The witness family.

Choose an injection $j$ of valid words into the nonnegative integers. Put $t_k=1/[100(k+1)]$ for $k\ge0$ and let $P_s=p_{t_{j(s)}}$ for each valid $s$. For every pair $(s,i)$, use (1) to obtain a ball $C_{s,i}$ with lower-line trace $\{P_s\}$ and upper-line trace $\{q_x:x\in J_{\operatorname{ch}(s,i)}\}$. In (1), take $t=t_{j(s)}$, $u$ the midpoint of the child interval, and $r$ its half-length. The root interval and reciprocal sequence give the required parameter bounds. The centres of these balls are pairwise distinct: different parents give different lower trace points, and different children of one parent have disjoint upper trace intervals.

Define the witness set
$$
 W=\{P_s:s\text{ valid}\}\cup\{q_x:x\in B\}.
$$
Each $P_s$ is covered exactly by the infinitely many child balls $C_{s,i}$. If $x\in B$, there are words of arbitrarily large count whose intervals contain $x$. Stripping trailing zeros gives valid prefixes with the same counts and containing $x$; the nonempty ones are children. Their count can be arbitrarily large, so infinitely many distinct child balls cover $q_x$.

Suppose both colours of a red-blue colouring of the child balls cover $W$. At each $P_s$ choose a red child; recursively starting at the root, this gives valid words $s_0,s_1,\ldots$ with $N(s_k)=k$, all the selected child balls red, and $J_{s_{k+1}}\subset J_{s_k}$. The closed intervals are nonempty and compact, so their intersection contains a point $x$. It belongs to $B$.

Any child ball $C_{s,i}$ containing $q_x$ satisfies $x\in J_{\operatorname{ch}(s,i)}$. Write $k=N(\operatorname{ch}(s,i))\ge1$. The valid words $\operatorname{ch}(s,i)$ and $s_k$ are comparable since both intervals contain $x$, and they have equal count $k$. They therefore coincide. The uniqueness of the child representation shows that $C_{s,i}$ is exactly the selected red child from $s_{k-1}$ to $s_k$. Thus no blue child ball covers $q_x$, a contradiction. This is the sibling-and-branch obstruction used by Elekes, Mátrai and Soukup ([2011](https://doi.org/10.4064/fm212-2-1); Lemma 7.3); the geometric realization above uses fixed-radius balls.

### Completion outside the witness set.

Put $L=\{0\}\cup\{t_k:k\ge0\}$, which is compact since $t_k\to0$. Then
$$
 M=\{p_t:t\in L\}\cup\{q_x:x\in K\}
$$
is compact and contains $W$. The only possible extra points of $M\setminus W$ are lower points $p_t$ with $t\in L$ and upper endpoints $q_{a_w}$. Call a centre safe if its closed unit ball is disjoint from $W$. We add only balls with safe centres.

First fix $y\notin M$. Since $M$ is closed, there is $d>0$ such that $\|y-a\|\ge d$ for every $a\in W$. Set $\delta=\min(d^2/4,1/2)$ and $\rho=1-\delta$. Choose $s\in\{-\rho,\rho\}$ so that $s y_4\ge0$, where $y_4$ denotes the fourth coordinate. Write $e_4$ for the fourth unit vector. For $c=y+s e_4$ and any $a\in W$, whose fourth coordinate is zero,
$$
 \|c-a\|^2=\|y-a\|^2+2s y_4+s^2\ge d^2+\rho^2>1.
$$
The last inequality follows from $0<\delta\le d^2/4$. Also $\|c-y\|=\rho<1$. With $b=\sqrt{d^2+\rho^2}>1$ put
$$
 \varepsilon=\min((b-1)/2,(1-\rho)/2)>0.
$$
The triangle inequality implies that every centre in the open $\varepsilon$-ball about $c$ is safe and its unit ball contains $y$.

Fix a countable dense set $D\subset\mathbb R^n$, and retain only its safe centres. Any nonempty open ball intersects $D$ infinitely: density implies that its intersection with $D$ is dense in that open ball, while every finite set is closed and cannot be dense in a nonempty Euclidean open ball. Consequently the retained centres give infinitely many unit balls through every $y\notin M$.

To handle the extra points in $M\setminus W$, put $e_k=t_k$ and $h_k=\sqrt{1-e_k^2}>0$ for $k\ge0$. At each lower point $p_t$ with $t\in L$, consider the centres
$$
 (e_k,0,t,h_k),\qquad k\ge0.
$$
Their unit balls meet $L_0$ only in $p_t$: the squared distance to $p_s$ is $1+(t-s)^2$. They miss $L_1$ because the squared distance to any upper point is at least $1+h_k^2>1$. If $p_t\notin W$, all these centres are safe. They are distinct in their first coordinates. At each upper endpoint $q_{a_w}$ consider the centres
$$
 (a_w,1,e_k,h_k),\qquad k\ge0.
$$
Their balls meet $L_1$ only in $q_{a_w}$ and miss $L_0$ by the same second- and fourth-coordinate bound. They are distinct in their third coordinates, and safe if the endpoint is not in $W$. The union $S$ of these candidate centres is countable, since it is indexed by $t\in L$ or finite binary words $w$ and integers $k\ge0$. Retaining only safe members of $S$ therefore covers each point of $M\setminus W$ infinitely often.

Finally let $C$ be the set of all tree centres and all safe members of $D\cup S$. This is a countable set. At every point of $W$, infinitely many tree centres give covering balls; points of $M\setminus W$ are covered infinitely by safe tangent centres; points outside $M$ are covered infinitely by safe dense centres. Possible coincidences between the added sets cause no problem, since the local subset of covering centres at any such point is infinite. A colouring covering the whole space in both colours would cover $W$ with tree balls in both colours, since all added balls avoid $W$. This contradicts the witness obstruction.

Distinct centres determine distinct closed unit balls: if $c\ne d$, the point $c+(c-d)/\|c-d\|$ has distance one from $c$ and distance $1+\|c-d\|>1$ from $d$. Thus the family of balls with centres in $C$ is countable and covers every point by infinitely many distinct members. Every member is a translate of the closed unit ball at zero. Two disjoint subcovers would induce the forbidden two-colouring after assigning any remaining members to one subcover.
□

## Related Work
The combinatorial obstruction has earlier realizations. János Pach, Gábor Tardos and Géza Tóth ([2009](https://doi.org/10.4153/CMB-2009-048-x); p. 455) use finite rooted-tree noncolourability. Elekes, Mátrai and Soukup ([2011](https://doi.org/10.4064/fm212-2-1); Theorem 7.2 and Lemma 7.3) use the infinite sibling-and-branch incidences to construct an indecomposable cover by closed rectangles. Máté Vizer ([2012](https://www.etd.ceu.edu/2013/vizer_mate.pdf#page=69); Claim 4.1.3 and Lemma 4.2.1, pp. 62–63), in a thesis dated 2012 with a declaration signed in 2013, realizes the incidences on two lines by slightly rotated closed unit squares and uses a global extension. The tree and extension strategy here follow these antecedents. The fixed-radius spherical realization on two skew lines and completion by unit balls give the specific result for translates of a closed ball.

Peter Mani-Levitska and Pach ([1988](https://courant.nyu.edu/~pach/publications/unsplittable.pdf); Theorem 1) construct, for each finite $k$, an indecomposable $k$-fold cover by open unit balls in dimensions at least three. Neither the finite multiplicity nor the open-ball convention is the one considered here. Pach and Dömötör Pálvölgyi ([2016](https://doi.org/10.1016/j.aim.2016.07.011); Theorem 8) construct an $\omega$-fold cover of $\mathbb R^4$ by translates of an unbounded set $C'\times[0,\infty)$, with $C'$ neither open nor closed. The finite-fold disk results in the same paper and the survey of [Pach, Pálvölgyi and Tóth (2014)](https://doi.org/10.1007/978-3-642-41498-5_9) likewise concern different families or multiplicities. In contrast, István Kovács and Tóth ([2015](https://doi.org/10.37236/4227); Theorem 1.3) prove a positive infinite-fold decomposition theorem for translates of closed centrally symmetric convex polygons in the plane. Elekes, Mátrai and Soukup's positive result for uncountable-fold covers by balls ([Elekes–Mátrai–Soukup (2011)](https://doi.org/10.4064/fm212-2-1); Corollary 7.5) does not apply to countable multiplicity.

A recent related result is Jared León's treatment of Property B for countable sets whose pairwise intersections are finite and never singletons ([León (2026)](https://arxiv.org/abs/2612.39222v1); Theorem 1.1). Our incidence family has singleton intersections: the sets of tree balls through a node point and a branch point descending through that node have exactly one common ball. Thus its noncolourability is outside the hypotheses of that positive theorem.

We do not determine the minimum dimension, settle the planar or three-dimensional closed-ball cases, or address the adjacent questions about cubes and arbitrary planar compact convex sets.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/06f7da389e88ba736044ae1b64d98d5bce203f6b/results/geometry/elekes-matrai-soukup-infinite-fold-unit-ball-covers/lean) verifies the actual two-line Euclidean distance identities, injective centres, binary intervals and compact-envelope argument, infinite witness incidences, obstruction to two colours, and completion by countably many safe centres. It establishes both the closed-ball and translate formulations for all $n\ge4$, without external theorem assumptions. It also checks that a partition into two covers is equivalent to the existence of two disjoint subcovers.

The prior Lean proof of Erdős problem 602, credited by León ([León (2026)](https://arxiv.org/abs/2612.39222v1); reference 3) to Cameron-Lyons, fyremael and PetrouilFan, is available in [their merged formalization](https://github.com/lefttosolve2/open-math-agents/blob/22861750a4856661bf68124dc18ff82b389774df/proofs/Erdos602.erdos_602.lean). It proves the positive no-singleton-intersection result, not the unit-ball construction above, and is not an input to our proof.

## AI Usage
OpenAI Dot developed the two-line realization and the resulting counterexample proof. The revised argument uses binary intervals, a compact envelope and explicit tangent centres.

## AI Reviewers
A separate AI research reviewer checked the original question, geometric and combinatorial proof, and related work. A subsequent independent AI reviewer checked the revised construction and replayed all eight Lean modules. No human expert review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/elekes-matrai-soukup-infinite-fold-unit-ball-covers/note.pdf) used a direct countably branching interval construction, the actual closure of the witness set and countable individual choices of additional balls. The new proof uses ternary binary intervals, a compact containing set, a countable dense set and explicit tangent sequences. The two-line geometry, tree obstruction and full conclusion are unchanged. The title now records the verified 2007 draft as well as the 2009 preprint.




## References

- Márton Elekes, Tamás Mátrai and Lajos Soukup, *On Splitting Infinite-Fold Covers*. Fundamenta Mathematicae 212(2), 95–127, 2011. [doi:10.4064/fm212-2-1](https://doi.org/10.4064/fm212-2-1); [arXiv:0911.2774v1](https://arxiv.org/abs/0911.2774v1).
- János Pach, Gábor Tardos and Géza Tóth, *Indecomposable Coverings*. Canadian Mathematical Bulletin 52(3), 451–463, 2009. [doi:10.4153/CMB-2009-048-x](https://doi.org/10.4153/CMB-2009-048-x).
- Máté Vizer, [*Decomposing $\omega$-Fold Coverings*](https://www.etd.ceu.edu/2013/vizer_mate.pdf). PhD thesis, Central European University, 2012.
- Peter Mani-Levitska and János Pach, [*Unsplittable Multiple Coverings with Balls*](https://courant.nyu.edu/~pach/publications/unsplittable.pdf). Manuscript, 1988.
- János Pach and Dömötör Pálvölgyi, *Unsplittable Coverings in the Plane*. Advances in Mathematics 302, 433–457, 2016. [doi:10.1016/j.aim.2016.07.011](https://doi.org/10.1016/j.aim.2016.07.011); [arXiv:1310.6900v4](https://arxiv.org/abs/1310.6900v4).
- János Pach, Dömötör Pálvölgyi and Géza Tóth, *Survey on Decomposition of Multiple Coverings*. In Geometry—Intuitive, Discrete, and Convex, Bolyai Society Mathematical Studies 24, Springer, 219–257, 2014. [doi:10.1007/978-3-642-41498-5_9](https://doi.org/10.1007/978-3-642-41498-5_9).
- István Kovács and Géza Tóth, *Multiple Coverings with Closed Polygons*. The Electronic Journal of Combinatorics 22(1), P1.18, 2015. [doi:10.37236/4227](https://doi.org/10.37236/4227); [arXiv:1403.2653v1](https://arxiv.org/abs/1403.2653v1).
- Jared León, *Almost Disjoint Families with No Singleton Intersections Have Property B*. Preprint, 2026. [arXiv:2612.39222v1](https://arxiv.org/abs/2612.39222v1).
