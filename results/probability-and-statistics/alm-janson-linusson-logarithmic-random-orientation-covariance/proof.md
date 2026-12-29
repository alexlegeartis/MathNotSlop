# Negative Reachability Covariance in Logarithmically Sparse Random Orientations (2013)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Alm, Janson and Linusson, [arXiv:1304.2016v1](https://arxiv.org/pdf/1304.2016v1#page=3), Open Problem 1.3, p. 3 (2013); [Electronic Journal of Probability, 2014](https://doi.org/10.1214/EJP.v19-2725), p. 3. This answers the explicit logarithmic-regime negativity clause, not the other two questions.

> Even showing that the covariance is negative when $p$ is of the order $(\log n)/n$ is open.

## 1. Statement

In the annealed model, for each unordered pair of vertices of $[n]$, independently choose one of the two arc directions with probability $p/2$ each, or no edge with probability $1-p$. Fix distinct vertices $a,s,b$. A directed path may have arbitrary finite length. Set $A=\{a\to s\}$ and $B=\{s\to b\}$, where arrows denote existence of directed paths. We prove the entire logarithmic clause, with a sharp asymptotic:

**Theorem.** For every $0<c<C<\infty$, uniformly over


$$
c\frac{\log n}{n}\le q\le C\frac{\log n}{n},\qquad q=p/2,
$$


as $n\to\infty$,


$$
\operatorname{Cov}(\mathbf1_A,\mathbf1_B)
 =-(1+o(1))\,nq^2(1-q)^{2n-2}.
 \tag{1}
$$


In particular it is strictly negative for every $p=\Theta((\log n)/n)$ and sufficiently large $n$, with no dependence on the choice of the three distinct labels. The constants in the little-oh may depend on $c,C$, which is precisely uniformity on any fixed logarithmic window.

The decisive mechanism is cancellation in the covariance, not simply deletion of unlikely nonisolation events. The four events of no appropriate arcs at a specified vertex dominate, but their leading probabilities cancel at a finer scale $nq^2$. We show that all nontrivial small components contribute a lower-order covariance: either their sets are nearly disjoint and their joint/product probability ratio differs from one by $O(nq^2)$, or their overlaps force one extra internal edge, costing $q$. This handles even very small fixed $c>0$, for which a naive error estimate on the separate failure probabilities would not suffice.

## 2. Truncation to small exact reachable sets

Write $O_v=\{w:v\to w\}$ and $I_v=\{w:w\to v\}$, including $v$ itself by the path of length zero. Put


$$
u=(1-q)^{n-1},\qquad d=nq^2 .
$$


Thus $d\to0$, $q/d=1/(nq)\to0$, and $u\le \exp(-q(n-1))$ decays as a fixed positive power of $n$, uniformly on our window; also $u\ge n^{-2C}$ for all sufficiently large $n$, since $\log(1-q)\ge-2q$ when $q\le1/2$. In particular $d u^2\ge c^2(\log n)^2 n^{-1-4C}$.

For a fixed vertex $v$ and a specified set $S$ of size $k$ containing it, $O_v=S$ if and only if (i) every element of $S$ is reachable from $v$ in the induced directed graph on $S$; and (ii) no arc from $S$ to its complement exists. Similarly $I_v=S$ is characterized by reverse reachability and no entering arc. Internal connectivity implies an oriented rooted spanning tree, obtained by choosing for every other vertex a predecessor on a shortest path (or a successor for an in-set). Using Cayley's $k^{k-2}$ trees for $k\ge2$, orientation probabilities $q^{k-1}$, and independence of internal and cut edges, the probability of size exactly $k$ for either type is at most


$$
\binom{n-1}{k-1} k^{k-2}q^{k-1}(1-q)^{k(n-k)}.
 \tag{2}
$$


For $2\le k\le n/2$, the elementary bound $\binom{n-1}{k-1}\le(en/(k-1))^{k-1}$ and $(k/(k-1))^{k-1}\le e$ imply that (2) is at most $e(enq)^{k-1} e^{-qkn/2}$. For all sufficiently large $n$, $enq\le n^{c/4}$. Summing the resulting geometric bound $e n^{-ck/4}$ shows


$$
\Pr(K<|O_v|\le n/2)+\Pr(K<|I_v|\le n/2)
 \le M_c n^{-c(K+1)/4}
 \tag{3}
$$


for each fixed integer $K\ge1$. Choose $K$ so large that $c(K+1)/4>4C+2$. Then (3) is $o(du^2)$. All constants henceforth may depend on this fixed $K,c,C$, but not on $q,n$ in the window.

Use the complementary failure events $F=A^c$, $G=B^c$; covariance is unchanged by complementing both indicators. If $F$ occurs, $O_a\cap I_s=\varnothing$, because a common vertex would concatenate two paths from $a$ to $s$. Hence one of these two sets has size at most $n/2$. Define


$$
\begin{split}
 F_1&=\{|O_a|\le K,\ s\notin O_a\},&
 F_2&=\{|I_s|\le K,\ a\notin I_s\},\\
 G_1&=\{|O_s|\le K,\ b\notin O_s\},&
 G_2&=\{|I_b|\le K,\ s\notin I_b\}.
 \end{split}
$$


Each $F_i\subseteq F$, each $G_i\subseteq G$, and by (3)


$$
\Pr(F\setminus(F_1\cup F_2))+
 \Pr(G\setminus(G_1\cup G_2))=o(du^2).
 \tag{4}
$$


Changing an indicator by an event of probability $\epsilon$, while keeping the other indicator bounded by one, changes covariance by at most $2\epsilon$ (apply the triangle inequality to joint expectation and product of expectations). Thus it suffices to find covariance of the indicators of these two unions to error $o(du^2)$.

Expand each union by inclusion–exclusion:


$$
X=\mathbf1_{F_1}+\mathbf1_{F_2}-\mathbf1_{F_1\cap F_2},\quad
 Y=\mathbf1_{G_1}+\mathbf1_{G_2}-\mathbf1_{G_1\cap G_2}.
 \tag{5}
$$


In each event in (5), expand into a disjoint sum of events specifying the exact set for each selected reachable set, of size at most $K$ and the displayed exclusion of the other endpoint. The two sets within a double term on either side are disjoint, because their intersection would give the forbidden path. We omit all nondisjoint choices within a double term. Covariance is bilinear, so we must sum covariances of pairs of such exact events, with their signs in (5). Call the event on the $X$ side $E_X$, on the $Y$ side $E_Y$. Each such pair consists altogether of $L$ selected typed sets, $2\le L\le4$, each of size at most $K$, and with designated roots at their respective labels $a,s,b$. The root $s$ may occur twice but only as the opposite types $I_s,O_s$; all other roots occur at most once.

Let $R$ denote the number of distinct selected roots, $H$ the sum of the sizes of all selected sets, $W$ their union, $w=|W|$, $U$ the union of selected out-sets, $V$ the union of selected in-sets, and $h=|U|+|V|$. Thus $h$ counts vertices of each type, allowing a vertex of both types to be counted twice, whereas $H$ counts all occurrences in selected sets. Both $H,w,h$ are bounded by $4K$.

Call a pair **separated** if sets with different roots are pairwise disjoint, and the two sets rooted at $s$, if both selected, intersect exactly at $s$. Otherwise call it overlapping. These two types exhaust the pairs. We estimate them separately.

## 3. Product-probability bound and relative interaction for separated pairs

For any exact pair, whether separated or not, the events on either side involve mutually disjoint sets within that side. With $l=1$ or $2$ selected sets on one side and size sum $h_0$, the number of needed internal edges is at least $h_0-l$ by connectedness, and they belong to the cuts' complement of internal edges. On the external edges joining the union of this side to the other $n-h_0$ vertices there is at least one forbidden orientation per vertex per exterior vertex. The probability of these forbidden orientations being absent is at most $(1-q)^{h_0(n-h_0)}$, since these unordered pairs of vertices are distinct. These external constraints are independent of internal edges. A union bound over the bounded number of possible internal edges gives the probability of the side at most


$$
M_K q^{h_0-l} u^{h_0}.
$$


Indeed the bound on absent orientations differs from $u^{h_0}$ by at most $(1-q)^{-h_0(h_0-1)}$, uniformly bounded; and the occurrence of at least $h_0-l$ internal edges costs at most a constant times $(2q)^{h_0-l}$. Internal edge connectivity need not be independent across different sides for this bound, because this is a bound on the product of their marginal probabilities. Consequently


$$
\Pr(E_X)\Pr(E_Y)\le M_K q^{H-L}u^H .
 \tag{6}
$$



For each fixed pattern of sizes and intersections of these sets, the number of choices of labels is at most $M_K n^{w-R}$: the $R$ distinct selected root labels are fixed, choose the remaining $w-R$ labels and assign them to sets in one of boundedly many ways. The number of possible patterns is also bounded solely by $K$, because there are at most $4K$ positions. Constants can absorb these patterns.

For separated pairs we now prove the uniform relative estimate


$$
|\Pr(E_X\cap E_Y)-\Pr(E_X)\Pr(E_Y)|
 \le M_K d\,\Pr(E_X)\Pr(E_Y).
 \tag{7}
$$


This is a multiplicative estimate, essential for the cancellation needed at small $c$.

An exact event is the conjunction of independent constraints on its internal unordered edges of each selected set, and of absent orientations on its other edges. Within a side its internal edge groups are disjoint and no cut constraint from another set of the same side falls on an internal edge, since these sets are disjoint.

First consider an unordered edge not internal to any selected set. Each side gives zero, one, or two forbidden orientations on that edge. If only one side restricts it, the joint probability factor equals the product factor exactly. If both sides restrict it, the ratio of the joint factor to the product factors is $1+O(q)$: all factors are among $1,1-q,1-2q$, and are uniformly bounded away from zero as $q\to0$. There are at most $\binom{4K}{2}$ such edges entirely inside $W$. For edges joining $W$ to its exterior, both sides can restrict the same edge only when the endpoint in $W$ belongs to selected sets from both sides. By separation it must be $s$, if both opposite rooted sets are selected. Then one side forbids the entering and the other the departing orientation. For each of these at most $n-1$ edges the exact factor ratio is


$$
\frac{1-2q}{(1-q)^2}=1-\frac{q^2}{(1-q)^2}.
 \tag{8}
$$


The product of these factors is $1+O(nq^2)=1+O(d)$ since $nq^2\to0$, by the elementary inequality $1-m\epsilon\le(1-\epsilon)^m\le1$ for $0\le\epsilon\le1$.

Next consider an internal edge of a selected set. No internal edge is shared by two different sets because they are either disjoint or meet only at $s$. A cut constraint from the opposite side can occur on this edge only if that shared vertex $s$ is an endpoint. In that case the internal reachability event is either reachability *to* $s$ using only simple paths or reachability *from* $s$. The forbidden arc due to the other side is respectively an arc leaving $s$ or entering $s$. These arcs are not needed by any simple path in the required direction. To justify the probability ratio even for a rare internal event, expose all non-root edges inside the set and at each root edge expose merely the indicator of the root-edge orientation that is relevant to the reachability event. The internal reachability event is measurable in these variables: a path can be made simple, and a simple path to the root never leaves it while one from the root never enters it. Conditional on the exposed indicators, any opposite orientation on such an edge is either impossible (if the relevant orientation is present), or has probability $q/(1-q)$ (if the relevant orientation is absent), independently across these edges. For $j\le K-1$ forbidden opposite arcs required by the other side, their joint absence conditional on the internal event therefore lies between $(1-q/(1-q))^j$ and $1$. The marginal absence probability on these edges in the other side is $(1-q)^j$. Their ratio is $1+O_K(q)$, uniformly; division is well defined since each internal reachability event has positive probability ($q>0$, a specified rooted tree suffices). The argument applies independently to each shared-root set. All remaining internal and external factors are on independent edge groups. Combining the finitely many $1+O_K(q)$ ratios with (8) gives $1+O_K(q+d)=1+O_K(d)$, since $q=o(d)$. This proves (7).

For separated pairs, root $s$ is the only possible duplicated vertex across sets, and if selected twice is the only duplicated occurrence. Hence $w=H-(L-R)$, or $w-R=H-L$. The only separated pairs with $H=2$ are the four pairs in which each side chooses one singleton (one of its two single terms). All other separated pairs have $H\ge3$. Summing (6) over their label choices gives at most


$$
M_K(nq)^{4K}u^3.
$$


Multiplying by the relative factor $M_K d$ in (7) gives $o(du^2)$, since $nq=O(\log n)$ and $u$ decays as a fixed positive power of $n$. This conclusion includes the double terms in (5) with their signs.

## 4. Overlapping pairs cost an extra internal edge

For pairs with overlap, we cannot use relative interaction (7). Instead bound joint and product probabilities separately at a finer order using connectivity. Let $g$ be the number of connected components of the intersection graph of the selected sets: its vertices are these $L$ sets, and two are adjacent exactly when they intersect. The union of the internal spanning rooted-path edges within each intersection component connects all vertices of its set union, when directions are ignored. Thus if all exact events occur, there are at least $w-g$ distinct underlying internal edges in $W$. Each intersection component contains at least one distinct designated root; a root repeated across sets belongs to just one component. Hence $g\le R$.

If two different-root sets intersect, at least two distinct roots belong to one intersection component, so $g\le R-1$. If no different-root intersection occurs but the pair is not separated, its two opposite-type sets share root $s$ and at least one other vertex $x\ne s$. Their required internal path conditions ensure both a directed path $s\to x$ within the out-set and a directed path $x\to s$ within the in-set. These give a nonconstant closed directed walk, which contains a directed cycle. There are no loops or opposite arcs of the same edge in this model, so a directed cycle has at least three distinct underlying edges and its undirected edges contain a cycle. Thus the relevant connected union on its vertices uses at least one more internal edge than a spanning tree. In either overlapping case the total internal edge count is at least $w-R+1$: in the first case $w-g\ge w-R+1$, in the second the directed-cycle case gives $w-g+1\ge w-R+1$.

The probability of that many internal edges, regardless of orientations, is at most $M_K q^{w-R+1}$ by a union bound over the finitely many edge subsets (each present edge has probability $2q$). Independently, for each vertex of $W$ and each vertex outside $W$, all the forbidden outgoing/incoming orientations of its types must be absent. Vertices of both types require both orientations absent, an event of probability $1-2q\le(1-q)^2$; vertices of one type require one orientation absent. Thus


$$
\Pr(E_X\cap E_Y)\le M_K q^{w-R+1}(1-q)^{h(n-w)}
 \le M'_K q^{w-R+1}u^h.
 \tag{9}
$$


This uses independence of all distinct unordered cut edges and their independence from internal edges. It remains valid for mutually incompatible events, whose joint probability is zero.

There are at least two typed root occurrences across an $X,Y$ pair; if both have the same root $s$, they have different types. Hence $h\ge2$. For $h\ge3$, summing (9) over at most $M_K n^{w-R}$ choices and all bounded patterns gives $O_K(q(nq)^{4K}u^3)=o(du^2)$. For $h=2$, we have $w\le2$. If $R=1$, both types occur only at the common root $s$, so the only way $h=2$ holds is both sets singleton, which is separated. Therefore in an overlapping pair with $h=2$, $R=2$, $w=2$, and there are only boundedly many choices of labels. Its total contribution by (9) is $O_K(q u^2)=o(du^2)$ because $q/d=1/(nq)\to0$. Hence the sum of all joint overlapping probabilities is $o(du^2)$.

For product probabilities, the overlap beyond the optional common root also reduces the label count. The only possible repeated designated root is $s$, so $L-R$ is either zero or one. If the pair is overlapping, $H-w\ge L-R+1$. To see this, without a repeated root a different-root intersection duplicates some vertex. With a repeated root there is already one duplication at $s$; the only possible overlap at $s$ is between the two sets rooted there, since by the exclusions in (5) neither $O_a$ nor $I_b$ contains $s$. Any additional intersection therefore duplicates another occurrence. Within each side sets are disjoint. Thus $H-L-w+R\ge1$. Also $H\ge3$, because two singleton events on opposite sides are separated (the same-root singleton pair shares exactly $s$). By (6), the summed product marginal probabilities of overlapping pairs are bounded by constants times


$$
n^{w-R} q^{H-L}u^H
 =(nq)^{w-R}q^{H-L-w+R}u^H
 \le (nq)^{4K} q u^3 .
$$


After summing the bounded patterns this is $o(du^2)$. The absolute value of covariance of each pair is at most its joint probability plus its product probability, so all overlapping pairs in (5) collectively contribute $o(du^2)$.

## 5. Evaluation of the surviving four terms

It remains only to evaluate pairs of two singleton exact events, one from each side. Each such event specifies that all the outgoing or incoming arcs of one specified vertex are absent, and has probability $u=(1-q)^{n-1}$. Put $\varepsilon=q^2/(1-q)^2$.

* Out-singleton $O_a=\{a\}$ and out-singleton $O_s=\{s\}$: exactly their common unordered edge $\{a,s\}$ is forbidden both ways, so their joint probability is $u^2(1-\varepsilon)$.
* In-singleton $I_s=\{s\}$ and in-singleton $I_b=\{b\}$: the same reasoning gives $u^2(1-\varepsilon)$.
* Out-singleton $O_a=\{a\}$ and in-singleton $I_b=\{b\}$: their shared edge $\{a,b\}$ has the same forbidden orientation $a\to b$ in both events, so the joint probability is $u^2/(1-q)$.
* In-singleton $I_s=\{s\}$ and out-singleton $O_s=\{s\}$: every one of the $n-1$ root incident edges forbids both orientations, so the joint probability is $u^2(1-\varepsilon)^{n-1}$.

Each of these terms has coefficient $+1$ in the bilinear expansion of (5). Subtracting the marginal product $u^2$ for each, their sum is


$$
u^2\left[-2\varepsilon+\frac{q}{1-q}+(1-\varepsilon)^{n-1}-1\right].
$$


Since $n\varepsilon\sim nq^2=d\to0$, we have $(1-\varepsilon)^{n-1}-1=-(1+o(1))d$; the other terms are $O(q)=o(d)$, uniformly on the window. All the preceding error terms are $o(du^2)$ by the fixed-$K$ construction. With (4) and (5), this proves (1).

## Related Work

The same authors' [earlier fixed-$p$ theorem](https://doi.org/10.1002/rsa.20358), [arXiv:0906.0720v2](https://arxiv.org/pdf/0906.0720v2#page=3), Theorem 2.1, p. 4 heuristic, and §5 exact reachable-set recursions are prior. For fixed $p$, the common-root double absence is negligible relative to the product of marginal absences. At $p=\Theta((\log n)/n)$ its relative deficit is small, of order $nq^2$, so the four singleton terms exhibit a fine cancellation. Our relative and overlap estimates control the complete covariance at this smaller scale. The 2013 source itself identifies the gap as $p\to0$. Related four-anchor and common-source questions are treated in [Leander–Linusson (2015)](https://doi.org/10.7146/math.scand.a-21163) and [Narayanan (2016)](https://arxiv.org/abs/1609.01003v2), respectively. No previously exact logarithmic-scale result was located in the scoped literature search.

## AI Usage

OpenAI Dot developed the proof and prepared the note.

## AI Reviewers

A separate OpenAI Dot researcher independently audited the source, uniformity, relative probability estimates, overlap-count and cancellation proof, and relevant prior work. No formal proof-assistant verification is claimed.
