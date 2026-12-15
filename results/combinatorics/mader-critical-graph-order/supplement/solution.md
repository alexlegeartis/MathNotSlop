# The Sharp Constant for the Order at Fixed Criticality

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For each fixed $\ell\ge3$ and every sufficiently large $k$, we construct an $\ell$-critically $k$-connected graph of order $(1+o(1))k^{\ell/(\ell-1)}$. This matches the upper bound of the companion note. We replace the absolute points of a projective polarity graph by small cliques and then complete the graph to degree $k$. The completion adds at most one edge between any two cliques, so it separates the neighborhoods of vertices that were twins.

## 1. The construction

Write $\kappa(G)$ for the vertex connectivity of a finite simple undirected graph $G$. We call $G$ *$\ell$-critically $k$-connected* if $\kappa(G-X)=k-|X|$ for every vertex set $X$ of size at most $\ell$. This is the criticality studied in [1, 2] for arbitrary vertex sets, not only connected ones.

**Theorem 1.** For fixed $\ell\ge3$ and every sufficiently large integer $k$, there is a $k$-regular, $\ell$-critically $k$-connected graph on $(1+o(1))k^{\ell/(\ell-1)}$ vertices.

We will give every set of at most $\ell$ vertices a common neighbor. Once $k$-regularity and $k$-connectivity hold, the neighborhood of this vertex is a minimum cut containing the given set, since the order is greater than $k+1$. Deleting the set therefore lowers connectivity by exactly its size.

Put $Q=k^{1/(\ell-1)}$ and let $q$ be the greatest prime at most $Q-\sqrt Q$. By the prime number theorem $q\sim Q$. Start with the standard projective orthogonality graph, including its loops for the moment; see Conlon [3, p. 5]. Its points are the one-dimensional subspaces of $\mathbb F_q^{\ell+1}$. Represent a point by a nonzero vector $x$ and put $H_x=\{y:x\cdot y=0\}$. The number of points, each hyperplane size and each intersection size for distinct hyperplanes are

$$
 N=1+q+\cdots+q^\ell,\qquad D=1+q+\cdots+q^{\ell-1},\qquad E=1+q+\cdots+q^{\ell-2}.
$$

Put $\rho=k-D$. Then $\rho=o(k)$ and $\rho\ge q^{\ell-3/2}/2$ for large $k$, since $Q^{\ell-1}-q^{\ell-1}\ge \sqrt Q\,Q^{\ell-2}$ and $D-q^{\ell-1}\le 2q^{\ell-2}$.

Let $I$ be the set of absolute points, those with $x\cdot x=0$. For every point $v$,

$$
 |I|\le 3q^{\ell-1},\qquad |I\cap H_v|\le 3q^{\ell-2}.
$$

Indeed, the quadratic form is nonzero on the vector hyperplane $v^\perp$. Otherwise polarization in odd characteristic would give $v^\perp\subseteq (v^\perp)^\perp$, contrary to dimension. In either vector space of dimension $d$ choose as first basis vector one on which the form is nonzero. Each choice of the last $d-1$ coordinates leaves at most two first coordinates, giving at most $2q^{d-1}/(q-1)$ projective zeros. Also $I$ is nonempty: the squares and the numbers $-1-z^2$ each form a set of size $(q+1)/2$, so $x^2+y^2=-1$ is soluble.

For each point $x$ take a fiber $C_x$ of size one off $I$ and of size $\ell+1$ on $I$. If the total is odd, increase a single fiber on $I$ to size $\ell+2$. Join distinct vertices of $C_x,C_y$ precisely when $x\cdot y=0$, allowing $x=y$. Thus each enlarged fiber is a clique. This fixed graph $G_0$ has even order $n=N+O_\ell(q^{\ell-1})$ and degrees between $D$ and $D+3(\ell+1)q^{\ell-2}$: a point with a loop loses itself but gains its other copies.

Given any $\ell$ vertices, the corresponding $\ell$ homogeneous linear equations in $\ell+1$ variables have a nonzero solution $x$. If $x$ is not absolute, it is not among the given points. If it is absolute, at least one vertex of $C_x$ was not chosen. In both cases we have a genuine common neighbor. In particular, there are no uncovered tuples, even with repeated coordinates. Before enlarging the fibers, a tuple lacking a common neighbor after loop removal must have included an absolute point $x$ with all entries in $H_x$. There were at most $\ell |I|D^{\ell-1}$ such tuples, at most

$$
 {\bf 1}_{v\in I} D^{\ell-1}+(\ell-1)|I\cap H_v| D^{\ell-2}
$$

with a prescribed vertex $v$ in a prescribed position.

## 2. Regularity and connectivity

Complete $G_0$ to degree $k$ by adding edges only between distinct nonorthogonal fibers, using at most one edge per unordered pair of fibers. An initial deficit $k-d_{G_0}(u)$ lies between $\rho/2$ and $\rho$ for large $k$, and their sum is even. For a vertex $x$ in a fiber $C$, call $C$ and every fiber joined to $C$ by an edge forbidden for $x$. The forbidden fibers contain at most $(\ell+2)(1+(\ell+2)k)$ vertices, as each fiber has size at most $\ell+2$ and degrees never exceed $k$.

Add allowable edges between deficient vertices until this is no longer possible. The remaining deficient vertices, if any, all lie in the fibers forbidden for one of them. Their total deficit is $O_\ell(k\rho)$, so $\Omega(n\rho)$ edges have already been added since $k=o(n)$. Take two remaining units of deficit at $x,y$, allowing $x=y$. At most $O_\ell(k\rho)$ added edges touch any fiber forbidden for $x$ or $y$, since the added degree at each vertex is at most $\rho$. Choose an added edge $uv$ outside all those fibers, remove it and add $xu,yv$. Both new pairs of fibers were unused and are distinct even if $x,y$ belong to the same fiber, since $u,v$ belong to different fibers. This consumes two units of deficit and increases the number of added edges by one. Iteration gives a $k$-regular graph $G$ containing every edge of $G_0$.

It remains to prove $\kappa(G)=k$. Suppose deleting fewer than $k$ vertices leaves nonempty sides $A,B$ with no edges between them, $|A|\le |B|$. Their sets of underlying points $U,W$ are disjoint since each fiber is a clique, and no point in $U$ is orthogonal to one in $W$. Moreover $|W|\ge n/(3(\ell+2))$. The symmetric incidence matrix $P_{xy}={\bf 1}_{y\in H_x}$, with loops included, has row sum $D$ and

$$
 P^2=(D-E)\mathrm{Id}+EJ,
$$

where $J$ is the all-ones matrix. In $0={\bf 1}_U^{\mathsf T}P{\bf 1}_W$ separate off the constant vectors. By the matrix identity and Cauchy–Schwarz,

$$
 \frac{D|U||W|}{N}\le\sqrt{D-E}\sqrt{|U||W|},\qquad
 |U|\le\frac{N^2(D-E)}{D^2|W|}=O_\ell(q).
$$

Thus $|A|=O_\ell(q)=o(k)$. The union of the neighborhoods of vertices of $A$ has size at most $|A|+k-1$. If $U$ contains two points, their two hyperplanes already give at least $2D-E-2=(2-o(1))k$ distinct neighbors in $G_0$, a contradiction. Otherwise $A$ lies in one fiber, so $|A|\le\ell+2$. A singleton is impossible by degree $k$. For two vertices in that fiber, the second has at least $\rho/2$ added neighbors, all outside the first vertex's neighborhood by the rule on pairs of fibers. This gives at least $k+\rho/2$ neighbors, again impossible. Hence $G$ is $k$-connected. As $n\sim q^\ell\sim k^{\ell/(\ell-1)}$, this proves Theorem 1.

## AI Usage

OpenAI Dot developed the proof and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] W. Mader, [On $k$-con-critically $n$-connected graphs](https://doi.org/10.1006/jctb.2002.2129), *J. Combin. Theory Ser. B* 86 (2002), 296–314.

[2] M. Kriesell, [Minimal connectivity](https://arxiv.org/pdf/1101.2357#page=9), arXiv:1101.2357 (2011), p. 9, Conjecture 3.10.

[3] D. Conlon, [Pseudorandom graphs](https://www.its.caltech.edu/~dconlon/PSlectures.pdf#page=5), lecture notes, p. 5.

