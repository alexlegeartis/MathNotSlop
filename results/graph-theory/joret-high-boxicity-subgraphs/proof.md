# Joret's High-Boxicity Subgraph Question (2018)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

> Does sufficiently large minimum degree guarantee a subgraph of arbitrarily prescribed boxicity? *Paraphrase of [Joret, Problem 31 (2018), p. 9](https://web.math.princeton.edu/~pds/barbados18/openproblems2018.pdf#page=9).*

## Related Work

The boxicity of a graph is the minimum dimension in which it is an intersection graph of axis-parallel boxes. At the 2018 Barbados Graph Theory Workshop, Joret asked whether for every $d$ there is some $f(d)$ such that every graph of minimum degree at least $f(d)$ contains a subgraph of boxicity at least $d$ (Joret 2018, Problem 31). The subgraph need not be induced: complete graphs have boxicity zero. In a different direction, Scott and Wood (Scott and Wood 2020) bound the boxicity of a graph in terms of its maximum degree. Their bound does not extract a high-boxicity subgraph from a prescribed host.



**Theorem 1**. *For every integer $d\geq2$, if a finite simple graph $G$ on at least one vertex has average degree at least $32(d-1)\log_2(2(d-1))$, then some spanning subgraph of $G$ has boxicity at least $d$.*



## Proof

Write $n=|V(G)|$, $m=|E(G)|$, and $k=d-1$. We count the adjacency patterns on the $m$ pairs that are edges of $G$, without imposing any condition on the remaining pairs. One coordinate of a box representation has the two endpoints $\ell_v,r_v$ of an interval for each vertex $v$. Intervals at $u$ and $v$ intersect exactly when both $\ell_u\leq r_v$ and $\ell_v\leq r_u$. The one-coordinate patterns on $E(G)$ are therefore governed by the $2m$ hyperplanes $$\ell_u=r_v,\qquad \ell_v=r_u
  \qquad(uv\in E(G))$$ in $\mathbb R^{2n}$.

It is enough to count the open regions. In any finite family of closed intervals, expand each interval by $\varepsilon>0$ at both ends. Choose $2\varepsilon$ smaller than every strictly positive endpoint separation $\,\ell_u-r_v$ or $\ell_v-r_u$ on the tested pairs; if none is positive, any $\varepsilon>0$ works. Each originally disjoint tested pair remains disjoint, and every comparison on these pairs is now strict. Thus every one-coordinate pattern is realised off the hyperplanes.

Let $R(s,r)$ be the largest number of open regions of $s$ hyperplanes in $\mathbb R^r$. Adding the last hyperplane creates at most the number of regions into which the preceding hyperplanes cut that hyperplane, so $R(s,r)\leq R(s-1,r)+R(s-1,r-1)$. With the zero-hyperplane and zero-dimensional base bounds this gives $R(s,r)\leq\sum_{j=0}^r\binom{s}{j}$. For $1\leq r\leq s$, applying the binomial theorem at $t=r/s$ gives $$\sum_{j=0}^r\binom{s}{j}
  \leq t^{-r}(1+t)^s
  \leq (es/r)^r .$$ Under our degree hypothesis $m\geq n$. Hence one interval coordinate yields at most $(em/n)^{2n}$ patterns. An intersection of $k$ such patterns records the adjacencies of $k$-dimensional boxes on the tested pairs. Graphs of smaller boxicity can be padded with identical intervals in the extra coordinates. Thus the number of adjacency patterns on $E(G)$ seen among graphs of boxicity at most $k$ is no more than $(em/n)^{2kn}$.

Each of the $2^m$ edge sets of spanning subgraphs of $G$ gives a different pattern on the tested pairs. Even allowing arbitrary edges on other pairs has not increased the bound on these patterns, so it remains to show $(em/n)^{2kn}<2^m$. Set $x=m/n$ and $L=\log_2(2k)\geq1$. Our hypothesis gives $x\geq16kL$. The function $x-2k\log_2(ex)$ is increasing for $x\geq16kL$ and at $x=16kL$ it is positive, since $$\log_2(e\,16kL)=3+\log_2 e+L+\log_2 L<8L.$$ At least one spanning subgraph therefore has boxicity greater than $k=d-1$.

For Joret’s question take $f(d)=\lceil32(d-1)\log_2(2(d-1))\rceil$ for $d\geq2$. For $d=1$, minimum degree at least one ensures at least two vertices, and the edgeless spanning subgraph has boxicity one.

## AI Usage

OpenAI Dot developed the proof by counting interval-adjacency patterns on the edges of a fixed host graph and derived an explicit average-degree threshold. No computational search is used.

## AI Reviewers

An independent review checked the exact original formulation, the removal of interval endpoint ties, the hyperplane region count, and the passage from one coordinate to boxes and spanning subgraphs.

## References




Joret, Gwenaël. 2018. “Problem 31 in Open Problems for the Barbados Graph Theory Workshop 2018.” Workshop problem list, p. 9. <https://web.math.princeton.edu/~pds/barbados18/openproblems2018.pdf#page=9>.





Scott, Alex, and David R. Wood. 2020. “Better Bounds for Poset Dimension and Boxicity.” *Transactions of the American Mathematical Society* 373 (3): 2157–72. <https://doi.org/10.1090/tran/7962>.
