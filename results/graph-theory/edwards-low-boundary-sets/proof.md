# Edwards's Low-Boundary Sets Question (2015)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

For $X\subseteq V(G)$ let $e(X)$ count the edges with both endpoints in $X$, and let $\partial X$ be the set of edges with exactly one endpoint in $X$. Given a simple graph with maximum degree $\Delta$, Edwards sought $r$ disjoint sets with $e(X)>0$ and $|\partial X|=O(r)e(X)$. After reporting a quadratic threshold in $r$, she asked:

> Is the same true if we just assume that $G$ has at least $O(r\Delta)$ edges? *[Edwards, Problem 12.1 (2015), p. 6](https://web.math.princeton.edu/~pds/barbados2015/probs.pdf#page=6) (Edwards 2015).*

## Related Work

The workshop list credits Chekuri and Chuzhoy for a cubic-in-$r$ threshold, Edwards and Seymour for a quadratic threshold, and Scott for a near-linear threshold with an additional high-degree assumption (Edwards 2015). For their treewidth application, Chekuri and Chuzhoy require all random classes to satisfy the bounds simultaneously and use concentration and a union bound (Chekuri and Chuzhoy 2013, Claim 4.1 and Appendix C). Here it suffices to retain $r$ good classes out of $2r$.



**Theorem 1**. *Let $G$ be a finite simple graph with $m$ edges and maximum degree $\Delta\ge1$, and let $r\ge1$ be an integer. If $m\ge128r\Delta$, there are $r$ pairwise disjoint sets $X$ with $e(X)>0$ and $|\partial X|\le32r\,e(X)$.*



## Proof

If $\Delta\le r$, a maximal matching has at least $m/(2\Delta)$ edges, since every edge touches a vertex covered by the matching. Choose the endpoint pairs of $r$ matching edges. Each has one internal edge and at most $2\Delta\le2r$ boundary edges.

Suppose $\Delta>r$. Give the vertices independent uniform labels from $\{1,\ldots,q\}$, where $q=2r$. For one class $X$ let $I=e(X)$ and $V=\sum_{v\in X}d(v)$. Then $$\mu:=\mathbb E I=\frac{m}{q^2},\qquad
  \mathbb E V=\frac{2m}{q}.$$ Two edge indicators in $I$ are independent for disjoint edges; for distinct edges with a common vertex the covariance is $q^{-3}-q^{-4}\le q^{-3}$. Simplicity ensures that such a pair shares just one endpoint. There are at most $\sum_v\binom{d(v)}2\le m(\Delta-1)$ unordered pairs of this kind. Thus $$\operatorname{Var} I\le \frac{m}{q^2}+\frac{2m\Delta}{q^3},\qquad
 \Pr(I<\mu/2)\le4\left(\frac{q^2}{m}+\frac{2\Delta q}{m}\right)
 \le\frac{32r\Delta}{m}\le\frac14.$$ Markov’s inequality gives $\Pr(V>8m/q)\le1/4$. Consequently each class has probability at least $1/2$ of satisfying both $I\ge m/(2q^2)>0$ and $V\le8m/q$. The expected number of classes satisfying both inequalities is at least $q/2=r$; hence some labeling has at least $r$ such classes. For each of them, $$|\partial X|\le V\le\frac{8m}{q}\le 16q\,e(X)=32r\,e(X).$$ This proves the assertion. If connected induced sets are desired, one may retain from each selected class a connected component with a positive internal edge count and no larger boundary-to-internal ratio: the edge counts add across the components, and the discarded components have nonnegative boundary.

## Sharp orders

A disjoint union of $r-1$ copies of $K_{1,\Delta}$ has $(r-1)\Delta$ edges but at most $r-1$ disjoint vertex sets with a positive internal edge count, since each such set uses a star center. The edge threshold therefore cannot be $o(r\Delta)$. Conversely, in $K_n$, the smallest of any $r$ disjoint vertex sets with internal edges has size $2\le s\le n/r$ and ratio $$\frac{|\partial X|}{e(X)}=\frac{2(n-s)}{s-1}\ge2(r-1).$$ Taking $n$ sufficiently large ensures the edge-count hypothesis at any fixed $r$. Thus the allowed ratio cannot be $o(r)$.

## AI Usage

OpenAI Dot derived the argument using surplus random classes, pairwise edge-indicator covariances, and the matching argument for low maximum degree. No computer-assisted proof step is used.

## AI Reviewers

A separate OpenAI Dot review checked the exact workshop question, covariance and adjacent-edge counts, the existence argument through the expected number of good classes, and the low-degree matching case.

## References




Chekuri, Chandra, and Julia Chuzhoy. 2013. “Large-Treewidth Graph Decompositions and Applications.” arXiv:1304.1577. <https://arxiv.org/abs/1304.1577>.





Edwards, Katherine. 2015. “Problem 12.1 in Open Problems for the 2015 Barbados Graph Theory Workshop.” Workshop problem list, p. 6. <https://web.math.princeton.edu/~pds/barbados2015/probs.pdf#page=6>.
