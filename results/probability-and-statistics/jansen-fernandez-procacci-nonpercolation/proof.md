# Question and result

Corollary C.2 in Jansen’s *Cluster Expansions for Gibbs Point Processes* gives nonpercolation in a random connection model under the Kotecký–Preiss condition. Jansen then asks whether the same conclusion follows from her Fernández–Procacci condition $(\mathrm{FP}_t)$ (Jansen 2019, Appendix C, final paragraph, arXiv v2 p. 39). The journal paper appeared in 2019; our precise text reference is the January 2020 revision of the preprint.

Let $m$ be the diffuse, $\sigma$-finite intensity measure of the Poisson process on the standard Borel space in that appendix. Conditionally on the Poisson points, independently connect each pair $x,y$ with probability $p(x,y)$, where $p$ is measurable and symmetric. For the source’s nonnegative potential $v$, $p=1-e^{-v}$. Add a point at $q$ and denote its component by $C(q)$. The hypothesis is that there exists a finite nonnegative measurable $a$ such that, for $m$-almost every $x$, $$\label{FP}
 1+\sum_{k\ge1}\frac{e^{tk}}{k!}\int
 \prod_{i=1}^{k}p(x,y_i)e^{a(y_i)}
 \prod_{i<j}(1-p(y_i,y_j))\,m^k(d\boldsymbol y)\le e^{a(x)} .$$ This includes $t=0$. No homogeneity or finite range is assumed.



**Theorem 1**. *Under <a href="#FP" data-reference-type="eqref" data-reference="FP">[FP]</a>, for $m$-almost every $q$, $$\mathbb E\sum_{n=1}^{|C(q)|} e^{t(n-1)}\le e^{a(q)} .$$ In particular $\mathbb E|C(q)|\le e^{a(q)}$ at $t=0$; for $t>0$, $$\mathbb E e^{t|C(q)|}\le 1+(e^t-1)e^{a(q)}.$$ There is almost surely no infinite component.*



# The nonpercolation answer

Write $Pg(x)=\int p(x,y)g(y)m(dy)$ and $w=e^a$. The one-child term in <a href="#FP" data-reference-type="eqref" data-reference="FP">[FP]</a> gives $1+e^tPw\le w$; iterating gives $$\sum_{j=0}^N e^{tj}P^j1\le w .$$ By the Poisson Mecke formula, $P^j1(q)$ is the expected number of ordered simple paths of length $j$ from $q$, since repeated coordinates have product intensity zero. Every vertex of $C(q)$ is the end of at least one such path. Taking $N\to\infty$ bounds the expected size by $w(q)$, proving nonpercolation for the component of the added point. Applying the one-point Mecke formula on a finite-intensity exhaustion then shows that almost surely no Poisson point belongs to an infinite component.

# The cluster-size moment

A rooted tree on a finite subset of graph vertices is admitted into the count if all its parent–child edges are present and all edges between siblings are absent. No other edges are prescribed. Let $A_h(q)$ be the expected sum of $e^{t(|T|-1)}$ over these trees of height at most $h$ rooted at $q$, including the singleton.

The multivariate Mecke formula writes $A_h$ as a sum over labeled trees with root label 1. The integral for each tree has one factor $p(x_i,x_j)$ per tree edge, one $1-p(x_i,x_j)$ for each pair of siblings, and one $m$-integral per nonroot label. Conditional independence gives these weights exactly: the required present and absent edge sets are disjoint. There are $(n-1)!$ relabelings of the nonroot vertices of an actual embedded tree, so the coefficient for each labeled term is $e^{t(n-1)}/(n-1)!$.

Decompose the labeled sums according to the root children and their subtrees. For an ordered list of subtree sizes $n_1,\dots,n_k$, including their roots, there are $(n-1)!/\prod_i(n_i-1)!$ ways to allocate the nonroot labels and specify the child roots. Removing the child order divides by $k!$. The sibling factors at the root remain outside the subtree integrals; the rest factorizes. In particular $A_0=1$ and $$A_{h+1}(q)=
 1+\sum_{k\ge1}\frac{e^{tk}}{k!}\int
    \prod_{i=1}^{k}p(q,y_i)A_h(y_i)
    \prod_{i<j}(1-p(y_i,y_j))\,m^k(d\boldsymbol y).$$ This is a factorization of nonnegative integrals, not an independence assumption about random subtrees in the original graph. Coincident integration coordinates have measure zero. By induction from <a href="#FP" data-reference-type="eqref" data-reference="FP">[FP]</a>, $A_h\le e^a$ almost everywhere; monotone convergence gives the same bound on the expected full weighted sum.

For each $1\le n\le |C(q)|$, there is a connected $n$-vertex induced subgraph containing $q$: start from the root and add an adjacent vertex until reaching size $n$. Depth-first search in this finite graph produces a spanning tree counted above. Indeed any edge to a vertex that later became a different child of the same parent would already discover it during the first child’s search. Thus no siblings are joined by graph edges. The weighted count is therefore at least $\sum_{n=1}^{|C(q)|}e^{t(n-1)}$ pathwise. Taking expectations gives the stated estimate, and summing the geometric series gives the exponential moment.

# Related work

The connection of positive cluster-expansion bounds with tree generating functions and Poisson branching is developed by Jansen (Jansen 2019). Here the new counting step is to retain the sibling exclusion weights by using depth-first trees. Betsch and Last (Betsch and Last 2021) prove a separate implication from comparison-model nonpercolation to Gibbs uniqueness; that implication is not claimed here. For a hard-core pair potential given by a fixed exclusion radius, the comparison graph is the Boolean intersection graph with balls of half that radius. For finite-valued potentials the comparison instead has probabilistic edges; the proof uses the actual connection kernel.

# AI Usage

OpenAI Dot identified the direct one-child path bound and derived the stronger component-size estimate by combining Poisson tree counts with the absence of sibling edges in a depth-first tree.

# AI Reviewers

An independent OpenAI research agent checked the Appendix C question, the operator iteration, the labeled subtree recurrence, sibling-exclusion property, and the moment and Mecke deductions.





Betsch, Steffen, and Günter Last. 2021. “On the Uniqueness of Gibbs Distributions with a Non-Negative and Subcritical Pair Potential.” arXiv:2108.06303. <https://arxiv.org/abs/2108.06303>.





Jansen, Sabine. 2019. “Cluster Expansions for Gibbs Point Processes.” *Advances in Applied Probability* 51 (4): 1129–78. <https://doi.org/10.1017/apr.2019.46>.




