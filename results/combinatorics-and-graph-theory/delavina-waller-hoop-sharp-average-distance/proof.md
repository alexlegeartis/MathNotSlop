> Paraphrased original question: What is a better upper bound on the average distance of graphs with a hoop of order t, other than that given by Lemma 5?

> Source: [original question](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r33/pdf#page=14).


# Question and answer

DeLaViña and Waller (DeLaViña and Waller 2008, 14, Problem 2) ask for a better bound on average distance in a graph having a *hoop* of order $t$, meaning a cycle subgraph (not necessarily induced) containing a dominating set. Throughout, graphs are finite, simple, and connected. Write $W(G)$ for the sum of distances over unordered pairs of distinct vertices, and $D(G)=W(G)/\binom n2$ for the average distance. Their Lemma 5 gives $D(G)<(t+3)/2$.

::: theorem
**Theorem 1**. *Let $n\ge t\ge3$. Put $$h=\lfloor t/2\rfloor,\quad q=\lfloor hn/t\rfloor,\quad r=hn-tq.$$ The maximum Wiener index of an $n$-vertex graph having a hoop of order $t$ is $$(n-t)(n-1)+\frac{(t-r)q(n-q)+r(q+1)(n-q-1)}2.$$ In particular the best possible bound depending only on $t$ is the strict inequality $$D(G)<2+\frac{\lfloor t^2/4\rfloor}{t}.$$*

# Proof

Fix a hoop $C_t$. Since its vertex set contains a dominating set, every vertex outside it has a neighbor on the cycle. Retain one such incident edge for each outside vertex, together with the $t$ cycle edges, and discard all other edges. This gives a spanning connected graph $H$ consisting of a cycle with attached leaves. Distances can only increase, so $W(G)\le W(H)$, strictly if any edge was discarded: that edge's endpoints are now at distance at least two.

For $i\in\mathbb Z/t\mathbb Z$, let $w_i\ge1$ denote one plus the number of leaves attached to cycle vertex $i$. Thus $\sum_i w_i=n$. For any two distinct vertices of $H$, their distance is the circular distance between their cycle projections plus one for each of the pair's members that is a leaf. This holds also for coincident projections. Hence $$W(H)=(n-t)(n-1)+\sum_{i<j} w_i w_j d_{C_t}(i,j).$$ For each $i$, let $A_i=\{i,i+1,\ldots,i+h-1\}$ be a cyclic arc and $X_i=\sum_{j\in A_i}w_j$. The circular metric is half the sum of the cut metrics of the $t$ arcs. Indeed, if two vertices have circular distance $d\le h$, the $h$ arc starts containing the first vertex and the $h$ starts containing the second overlap in exactly $h-d$ positions: the second potential wraparound overlap is empty because $t-d\ge h$. Thus exactly $2d$ arcs contain just one of the two vertices. For even $t$ the complementary arcs are counted separately, including at the antipodal distance $d=h$. Consequently $$\sum_{i<j}w_iw_jd_{C_t}(i,j)
 =\frac12\sum_i X_i(n-X_i),\qquad \sum_i X_i=hn.$$ For integers of total sum $hn$, the sum on the right is maximized when all entries differ by at most one. Transferring one unit from $X$ to $Y$ when $X>Y+1$ increases the unhalved sum by $2(X-Y-1)>0$. The maximal value is attained with $t-r$ entries $q$ and $r$ entries $q+1$.

These conditions can be realized simultaneously by actual cycle weights. For integer $i$ define $$w_i=\lfloor(i+1)n/t\rfloor-\lfloor in/t\rfloor.$$ The sequence is $t$-periodic and each weight is at least one. Its sum over one period is $n$, while every $h$-arc sum is $\lfloor(i+h)n/t\rfloor-\lfloor in/t\rfloor$, which equals $q$ or $q+1$. Attach $w_i-1$ leaves at each cycle vertex and retain no further edges. The resulting graph attains the upper bound. This proves the exact formula. In fact equality is characterized by this class of cycle-with-leaves graphs whose $h$-arc weights differ by at most one. At $n=t$ the formula reduces to the usual cycle Wiener index.

Put $c=h(t-h)/t=\lfloor t^2/4\rfloor/t$. Real concavity gives $\sum_i X_i(n-X_i)\le cn^2$, hence $$D(G)\le 2-\frac{2t}{n}+\frac{cn}{n-1}
 =2+c-\frac{2t}{n}+\frac{c}{n-1}<2+c,$$ because $c\le t/4$, $n\ge t\ge3$. This improves Lemma 5 for every $t\ge3$, as $(t+3)/2-(2+c)\ge t/4-1/2>0$. For $n$ a multiple of $t$, attach the same number of leaves at each vertex; then the real concavity bound is exact and the displayed expression tends to $2+c$. Thus no smaller constant depending on $t$ alone is valid.

# Related Work

The spanning reduction and circular cut identity are elementary; the new bound uses their simultaneous integer saturation. DeLaViña, Pepper and Waller (DeLaViña, Pepper, and Waller 2009) study average distance in terms of domination parameters, rather than a prescribed hoop. This result is solely about the vertex-dominating cycle in Problem 2, not the separate prescribed-diameter Conjecture 7, edge-dominating cycles, or other graph-distance conjectures. Targeted searches of the prior literature and open-problem/proof catalogues found no matching exact result, which is not an absolute priority guarantee.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the cycle-cut extremal argument, checked the exact primary statement and scope, and prepared the proof and source comparison. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot root reviewer independently checked the original source, spanning reduction, odd and even arc cuts, integer equalization, explicit extremizers, and the strict limiting bound. No human peer or Lean review is claimed.


# References

DeLaViña, Ermelinda, Ryan Pepper, and Bill Waller. 2009. "A note on dominating sets and average distance." *Discrete Mathematics* 309 (8): 2615--19. <https://doi.org/10.1016/j.disc.2008.03.018>.

DeLaViña, Ermelinda, and Bill Waller. 2008. "Spanning Trees with Many Leaves and Average Distance." *Electronic Journal of Combinatorics* 15 (1): R33. <https://doi.org/10.37236/757>.

Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
