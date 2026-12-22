# Original question

For a finite simple graph $G$, write $L(G)$ for its line graph. Let $\operatorname{eq}(L(G))$ be the smallest number of subgraphs, each a disjoint union of cliques, covering all edges of $L(G)$. The orientation covering number $\sigma(G)$ is the smallest number of orientations of $G$ such that every pair of distinct incident edges is directed away from its common endpoint in at least one of the orientations.

Esperet, Gimbel, and King (Esperet, Gimbel, and King 2009, 4) conjectured that

> $\sigma(G)\leq\operatorname{eq}(L(G))+1$ for all connected $G$, unless $G$ is a triangle. *[Esperet, Gimbel, and King, p. 4](https://kam.mff.cuni.cz/kamserie/clanky/2009/s927.pdf#page=4) (Esperet, Gimbel, and King 2009)*

# Related Work

Esperet, Gimbel, and King (Esperet, Gimbel, and King 2010) proved the lower bound $\operatorname{eq}(L(G))\leq\sigma(G)$, equality for triangle-free $G$, and the upper bound $\sigma(G)\leq3\operatorname{eq}(L(G))$ in general. Janzer (Janzer 2021) answered their separate question about whether $\sigma(G)=\sigma(K_{\chi(G)})$. His characterization by maximal intersecting families, together with the counts in (Brouwer et al. 2013; Jäkel 2023; Van Hirtum et al. 2024), is an input to our proof.

# Proof of the conjecture



**Theorem 1**. *For every finite simple connected graph $G\ne K_3$, $$\operatorname{eq}(L(G))\le \sigma(G)\le \operatorname{eq}(L(G))+1.$$ The bound and the exception are both sharp.*



Write $k=\operatorname{eq}(L(G))$. The lower bound is the original observation: each orientation gives disjoint cliques in the line graph, one on the edges leaving each vertex. If $k=0$ the requisite wedge cover is vacuous (or take one orientation). If $k=1$ and $G$ is connected, its edges are pairwise incident, so $G$ is a star or triangle (the pairwise intersecting 2-subsets forming one clique have this simple classification). The star is covered by its outward orientation. With $k=1$, the excluded triangle has $\sigma=3$: each orientation can cover at most one corner, and three choices of source suffice. A triangle with a pendant edge has $k=2$ (use the clique of three triangle edges, then the star of three edges at the attachment vertex; its line graph is not a clique) and $\sigma=3$ (the same three necessary triangle sources, and the proved bound). This is the original sharpness example.

Let $\lambda(j)$ count maximal intersecting families of subsets of $[j]$. Such families are upward closed and choose exactly one set from every complementary pair. For the latter, if $S$ is absent and can’t be added, some member is disjoint from $S$, hence upward closure gives its complement. We only need the following direction of Janzer’s Theorem 3 (Janzer 2021): $\chi(G)\le\lambda(j)$ implies $\sigma(G)\le j$. Indeed, assign each proper color a distinct maximal intersecting family. For an edge $uv$, those two families are distinct, so their union is not intersecting; choose a disjoint member from each. Orient the edge out of each endpoint in the orientations indexed by its chosen set, filling remaining indices arbitrarily. This is consistent and covers each wedge because the two chosen sets at its center intersect. Thus for $k\ge2$ it suffices to show $\chi(G)\le\lambda(k+1)$.

## Star labels and triangle labels

Delete successively vertices of degree at most $k+1$, leaving a possibly empty induced graph $H$ of minimum degree at least $k+2$. Any coloring bound $\ge k+2$ for $H$ will extend to $G$ by reversing the deletions. The inequalities below with $\lambda(k+1)$ always have this property. Restrict a cover by $k$ equivalence subgraphs to $L(H)$; fill absent line-graph vertices with singleton classes.

Every class in each such partition is either contained in a star of $H$, or consists of the three edges of a triangle of $H$. Classify each singleton arbitrarily as a star at one endpoint. A two-edge class has its common endpoint as center. For $e=uv$, let $S_v(e)$ and $S_u(e)$ be the index sets of its classes centered at $v$ and $u$; let $T(e)$ be the indices of its triangle classes. They partition $[k]$. At $v$, any distinct incident edges $e,f$ with $S_v(e)\cap S_v(f)=\varnothing$ must appear together in a triangle class. Each index of $T(e)$ supplies at most one such partner at a fixed endpoint. In particular at most $|T(e)|$ incident edges conflict with $e$ in this sense. Every $S_v(e)$ is nonempty: otherwise all $d_H(v)-1\ge k+1$ incident partners would require distinct triangle indices. Hence $|T(e)|\le k-2$.

## General coloring bound

At each vertex choose a maximal pairwise-intersecting subfamily of the distinct realized star labels, then extend it to a maximal intersecting family of subsets of $[k]$. Any label $B$ not selected initially is disjoint from a selected label $A$. With one fixed incident edge having label $A$, all occurrences of $B$ are distinct conflicting partners, at most $k-2$ in number. They remain rejected after extension. The empty label is not realized and the full label cannot be rejected. Thus at most $b=(k-2)(2^k-2)$ incidences per vertex have labels rejected by its extended family.

Use the extended families as $\lambda(k)$ coarse colors. In a class, the endpoint labels on every edge are disjoint, so at least one endpoint rejects its label. Orient toward the other endpoint from a rejecting endpoint (either if both reject). Outdegree at most $b$ implies every induced subgraph has at most $b$ times its order many edges, whence degeneracy at most $2b$. Coloring separately yields $$\chi(H)\le B(k)\lambda(k),\qquad B(k)=2(k-2)(2^k-2)+1. \tag{1}$$

## The four small nontrivial cases

For $k=2$, the two endpoint labels on every edge are nonempty disjoint singletons and leave no triangle label. At each vertex all the singleton labels agree, so the core is bipartite. Four colors suffice on $G$.

For $k=3,4,5$, put vertices with a singleton label in classes $W_i$, selecting one $i$ at each such vertex, and let $W_*$ have none. In $H[W_i]$ an edge cannot contain $i$ at both endpoints. Direct each such edge out of an endpoint lacking $i$, choosing arbitrarily if both do. At that endpoint, fix one witnessed singleton $\{i\}$; any outgoing edge conflicts with this witness, so there are at most $k-1$ such edges. Thus $\chi(H[W_i])\le2k-1$.

If $k=3$, an edge of $H[W_i]$ cannot lack $i$ at both ends: its nonempty disjoint endpoint labels would exhaust the other two labels, leaving only $i$ for a triangle, which could not contain the witnessed edge bearing star label $\{i\}$. For an edge missing $i$ at just its tail, the conflict with the witness requires a triangle label. Both endpoint labels therefore are singletons and the unique remaining index is the edge’s triangle index. Two such outgoing edges at a vertex must have different triangle indices, since the fixed witness can participate in only one triangle class at a fixed index. Their singleton labels (the two alternatives to $i$) are consequently different, so they conflict with one another, but their triangle index sets are disjoint. Contradiction. The outdegree bound is one and each $W_i$ is 3-colorable. The set $W_*$ is independent because two endpoint labels each of size at least 2 cannot be disjoint when $k=3$. Thus $\chi(H)\le10$.

For $k=4$, every edge in $H[W_*]$ uses at least two star labels at each endpoint, so it leaves no triangle label. All incident labels within this subgraph therefore intersect pairwise. Extend them to maximal intersecting families: endpoints on an edge receive distinct families because their labels are disjoint. Hence $\chi(H[W_*])\le\lambda(4)$, and $\chi(H)\le4\cdot7+12=40$.

For $k=5$, every edge in $H[W_*]$ has at most one triangle label and each endpoint label has size 2 or 3 (the other end has at least 2). The conflict graph on edge incidences at a fixed vertex in this subgraph is a matching. A label occurring in a conflicting pair occurs only once there: a repeated copy would give the partner two conflicts. There are at most $\binom52+\binom53=20$ such incidences, so delete one from each of at most ten pairs. The retained labels intersect pairwise and extend to maximal intersecting families. Within each family class, directed by rejected incidences as in (1), outdegree is at most 10, since only deleted incidences can be rejected. Consequently $\chi(H)\le 5\cdot9+21\cdot81=1746$. The four bounds $4,10,40,1746$, after allowing at least $k+2$ colors for the deleted vertices, are at most $\lambda(3),\lambda(4),\lambda(5),\lambda(6)$, respectively.

## The numerical comparison for every $k\ge6$

Brouwer, Mills, Mills, and Verbeek (Brouwer et al. 2013, Proposition 1.2) give $$(\lambda(1),\ldots,\lambda(9))=
 (1,2,4,12,81,2646,1422564,229809982112,423295099074735261880).$$ There are elementary bounds (also (Brouwer et al. 2013, Lemmas 2.1–2.2)) $$\lambda(j)\ge 2^{b_j},\qquad
 b_{2r}=\tfrac12\binom{2r}{r},\quad b_{2r+1}=\binom{2r}{r-1},\qquad
 \lambda(j)\le D(j-1),$$ where $D(m)$ is the Dedekind number. For the lower bound in even size, choose freely one set from each central complementary pair, include larger sets, and exclude smaller ones. In odd size $2r+1$, choose freely one set from each pair consisting of an $r$-set containing a fixed point and its complement; for all other pairs choose the larger set. These are intersecting: all the chosen $r$-sets contain the fixed point, and the only possible disjoint pair across layers $r,r+1$ would be a complementary pair. The upper bound follows by restricting a maximal family to subsets without a fixed point, since upward closure survives and complementary choices recover the other slice.

Finite comparisons in (1) (the last two entries in the right column are lower bounds): $$\begin{array}{c|r|r|l}
k&B(k)& \text{upper bound for } B(k)\lambda(k)& \text{lower bound for }\lambda(k+1)\\\hline
6&497&1315062&1422564\\
7&1261&1793853204&229809982112\\
8&3049&700690635459488&423295099074735261880\\
9&7141&3022750302492684505085080&2^{126}\\
10&16353&16353\,D(9)&2^{210}
\end{array}$$ For $k=10$ we use the independently computed value (Jäkel 2023; Van Hirtum et al. 2024) $D(9)<2^{138}$, so even $2^{152}$ is an adequate upper bound.

For an elementary uniform comparison from $k=11$, let $m(F)$ denote the number of inclusion-minimal members of a maximal intersecting family $F$ on $[k]$. The number of intersecting upsets on $[k]$, including the empty upset, is exactly $\lambda(k+1)$. A restrict-to-old-sets map gives the bijection: an upset $U$ of mutually intersecting subsets determines the maximal family whose old sets form $U$ and which includes $S\cup\{k+1\}$ exactly when $[k]\setminus S\notin U$. Any mixed disjoint pair would contradict upward closure of $U$; the complementary choices ensure maximality.

If we remove $r$ distinct minimal members from $F$, the remaining $U$ is such an upset. It already fixes the choices on all but $r$ complementary pairs, so there are at most $2^r$ maximal families containing $U$. For any pair $(F,U)$ formed by removing minimal members the value $r=2^{k-1}-|U|$ depends on $U$ alone. Summing weight $2^{-r}$ over all these pairs counts each $U$ at most once and gives $$\lambda(k+1)\ \ge\ \sum_F (3/2)^{m(F)}. \tag{2}$$ For $k=11$, at most $\sum_{j=0}^{27}\binom{2048}{j}\le28\binom{2048}{27}<2^{209}$ families have fewer than 28 minimal members, since their minimal members determine them. The estimates $\lambda(11)\ge2^{210}$ and $3^{28}=22876792454961>36829\cdot2^{29}=19772418818048$ imply from (2) that $\lambda(12)>B(11)\lambda(11)$, where $B(11)=36829$.

For $k\ge12$, the number of families with fewer than $3k$ minimal members is less than $2^{3k^2}$, by the geometric bound on $\sum_{j<3k}\binom{2^k}{j}$. It is less than half of $\lambda(k)$: $b_{12}=462>3\cdot12^2+1$, and $b_{j+1}\ge (3/2)b_j$ for $j\ge12$ by the displayed binomial formulas, while $3(j+1)^2+1\le(3/2)(3j^2+1)$. Formula (2) gives $\lambda(k+1)>\tfrac12(3/2)^{3k}\lambda(k)$. Since $(27/16)^k>4k$ at $k=12$ and the left side grows faster at each step, the factor $\tfrac12(3/2)^{3k}$ exceeds $2k2^k>B(k)$. This completes the comparison and the proof.

# AI Usage

OpenAI Dot developed the star- and triangle-label coloring, the small-parameter cases, and the weighted count of intersecting upsets. It checked the original problem and compared the bound with published exact counts. No new large computation is used.

# AI Reviewers

An independent OpenAI Dot reviewer verified the exact original scope, the incidence-label argument, all small cases, the counting comparison for arbitrary parameters, and the finite integer inequalities.





Brouwer, A. E., C. F. Mills, W. H. Mills, and A. Verbeek. 2013. “Counting Families of Mutually Intersecting Sets.” *The Electronic Journal of Combinatorics* 20 (2): P8. <https://doi.org/10.37236/2693>.





Esperet, Louis, John Gimbel, and Andrew D. King. 2009. “Covering Line Graphs with Equivalence Relations.” 2009-927. Charles University, KAM-DIMATIA Series. <https://kam.mff.cuni.cz/kamserie/clanky/2009/s927.pdf>.





———. 2010. “Covering Line Graphs with Equivalence Relations.” *Discrete Applied Mathematics* 158 (17): 1902–7. <https://doi.org/10.1016/j.dam.2010.08.012>.





Jäkel, Christian. 2023. “A Computation of the Ninth Dedekind Number.” *Journal of Computational Algebra* 6–7: 100006. <https://doi.org/10.1016/j.jaca.2023.100006>.





Janzer, Barnabás. 2021. “A Note on the Orientation Covering Number.” *Discrete Applied Mathematics* 304: 349–51. <https://doi.org/10.1016/j.dam.2021.08.006>.





Van Hirtum, Lennart, Patrick De Causmaecker, Jens Goemaere, Tobias Kenter, Heinrich Riebler, Michael Lass, and Christian Plessl. 2024. “A Computation of the Ninth Dedekind Number Using FPGA Supercomputing.” *ACM Transactions on Reconfigurable Technology and Systems* 17 (3): 40:1–28. <https://doi.org/10.1145/3674147>.




