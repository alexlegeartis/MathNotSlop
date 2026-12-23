# Questions and capacity events

For a random closed set $X\subset\mathbb R^d$, write $T(K)=\mathbb P(X\cap K\ne\varnothing)$ for compact $K$. Open Problems 4.36 and 4.37 of Molchanov’s *Theory of Random Sets* (Molchanov 2005, 65) ask for capacity-functional characterizations of almost-sure membership in the convex ring and the existence of unbounded connected components, respectively. Choquet’s theorem determines the law of a random closed set from $T$; we provide explicit finite tests and limits, rather than only that abstract implication.

For compact sets $K,B_1,\ldots,B_m$, the event of missing $K$ and hitting every $B_i$ has probability $$\sum_{J\subset\{1,\ldots,m\}}(-1)^{|J|}
 \left[1-T\left(K\cup\bigcup_{j\in J}B_j\right)\right].$$ Consequently finite unions of such events also have probabilities calculable from $T$, because their intersections again have the same form. This is ordinary inclusion–exclusion.

# Convex-ring membership

For a closed deterministic set $Y$, say it is $k$-coverable if it is the union of at most $k$ closed convex sets, not yet requiring boundedness. Finite points in $Y$ define a finite hypergraph: an edge is a nonempty set of at most $d+1$ of the point indices whose convex hull is not contained in $Y$. A proper $k$-coloring is one with no monochromatic edge. The points may be chosen arbitrarily.



**Theorem 1**. *The set $Y$ is $k$-coverable if and only if every such finite hypergraph is $k$-colorable. Consequently one can calculate $p_k=\mathbb P(X\text{ is not }k\text{-coverable})$ by the following countable capacity tests.*





*Proof.* A convex covering gives a coloring, by choosing one covering member per point. Conversely suppose every finite obstruction can be colored. Use compactness of the product $\{1,\ldots,k\}^Y$. Each forbidden monochromatic edge imposes a clopen constraint; the finite-intersection property gives a single coloring satisfying all constraints. By Carathéodory’s theorem, the convex hull of each color class is contained in $Y$; by closedness, so is its closed convex hull. These finitely many closed convex hulls cover $Y$.

To express failure via $T$, enumerate all finite families of closed rational balls $B_i\subset\mathbb R^d$, finite hypergraphs on their indices with chromatic number greater than $k$ and edges of size at most $d+1$, and all choices of rational nonnegative weights $\lambda_{e,i}$ summing to one on each edge $e$. Define compact sets $$K_e=\sum_{i\in e}\lambda_{e,i} B_i,\qquad K=\bigcup_e K_e.$$ A tested event is that $X$ hits each $B_i$ and misses $K$. On that event, choose a point from each intersection. Every hyperedge’s chosen convex combination lies outside $X$, so the resulting finite obstruction prevents $k$-coverability. Conversely, if not $k$-coverable, choose a finite obstruction. For each edge there is a convex combination outside the closed set $X$; choose rational weights sufficiently close to those coefficients so the combination remains outside. Take sufficiently small closed rational balls around the chosen points so that every indicated Minkowski combination still lies in the open complement. This gives a tested event.

The failure event is therefore the union of the countably many tested events. Its probability $p_k$ is the increasing limit of the probabilities of the first $n$ events’ union, each computed by inclusion–exclusion from $T$. ◻



Boundedness also has an explicit test: $$p_\infty=\lim_{R\to\infty}\lim_{S\to\infty}
 T(\{x:R\le\|x\|\le S\})$$ is the probability of unboundedness, by continuity of probability for monotone sequences. A bounded closed set is in the convex ring precisely when it is $k$-coverable for some finite $k$, because the closed convex covering members above are then compact. Hence $$\boxed{\ X\text{ is in the convex ring almost surely }
 \iff p_\infty=0\text{ and }\lim_{k\to\infty}p_k=0.\ }$$ This is a concrete capacity-only characterization for Open Problem 4.36. For a fixed deterministic bound $k$, every tested event’s probability must vanish, in addition to boundedness.

# Unbounded connected components

Write $s:\mathbb R^d\to S^d\setminus\{\infty\}$ for a one-point compactification chart and set $K=s(X)\cup\{\infty\}$, a compact set even if $X$ is unbounded. Triangulate the sphere into finitely many closed connected cells with mesh tending to zero. A cell is occupied if it meets $K$. Cells containing $\infty$ are always occupied; every other cell has compact inverse image in $\mathbb R^d$ so its hit probability and joint occupancy patterns are determined by the preceding formula. Join occupied cells whenever they intersect. For positive integers $R,n$, let $E_{R,n}$ be the event that the graph for the $n$th mesh contains a path from a cell meeting $s(\overline B_R)$ to a cell containing $\infty$. Each $\mathbb P(E_{R,n})$ is a finite sum of occupancy-pattern probabilities.



**Theorem 2**. *Let $A_R$ be the event that an unbounded connected component of $X$ meets $\overline B_R$. Then $\mathbf1_{E_{R,n}}\to\mathbf1_{A_R}$ pointwise. In particular the percolation probability is $$\mathbb P(X\text{ has an unbounded component})
 =\lim_{R\to\infty}\lim_{n\to\infty}\mathbb P(E_{R,n}).$$*





*Proof.* If $A_R$ holds, the closure in the sphere of the image of that component is a connected compact set meeting both $s(\overline B_R)$ and $\infty$. The graph of the cells meeting this connected set contains a path between the two endpoints, so every $E_{R,n}$ holds.

Conversely, if infinitely many meshes admit such a path, take the union of the closed cells of each path. It is compact and connected because consecutive cells intersect. It contains $\infty$, meets the fixed compact set $s(\overline B_R)$, and lies in a mesh-sized neighborhood of $K$. Compactness of the hyperspace of nonempty compact subsets of the sphere gives a Hausdorff-convergent subsequence. Its limit $H\subset K$ is compact connected, contains $\infty$, and contains a point $x\in s(\overline B_R)$.

The component $D$ of $H\setminus\{\infty\}$ containing $x$ has closure meeting $\infty$ (boundary bumping). For completeness, if its closure avoids $\infty$, it is compact and closed in $H$; choose a closed neighborhood $N$ of $D$ within $H\setminus\{\infty\}$ with $D$ in its relative interior. The component of $x$ in $N$ is $D$. In a compact metric space components equal quasicomponents. For every point of the compact relative boundary of $N$, one can choose a clopen subset of $N$ containing $D$ and excluding that point. Finitely many such sets intersect in a nonempty clopen subset avoiding the boundary. It is clopen in $H$, and avoids $\infty$, contradicting connectedness of $H$.

Thus $s^{-1}(D)$ is a connected unbounded subset of $X$ meeting $\overline B_R$, and its component in $X$ is unbounded. This proves the stated pointwise convergence. Apply dominated convergence and the increasing union over $R$. ◻



This answers the specific continuum-percolation question, involving connected components rather than path components. No assertion that a single simple algebraic condition replaces these countable tests is made.

# Related work

The source’s capacity theory, Carathéodory’s theorem, compactness and the boundary-bumping principle are classical. The contribution is the explicit capacity tests and exact probability limits. Targeted searches did not locate the same answers to the 2005 questions; the revised 2017 edition’s corresponding full chapter was not accessible, so no claim about its question status or absolute priority is made.

# AI Usage

OpenAI Dot research agent developed the finite coloring obstructions and the occupied-mesh percolation characterization. The coordinating OpenAI Dot prepared the proof and checked the probability limits and topological boundary argument.

# AI Reviewers

Separate coordinating AI mathematical review verified the proofs and original question scope. No human or formal proof-assistant verification claimed.





Molchanov, Ilya. 2005. *Theory of Random Sets*. Springer. <https://doi.org/10.1007/1-84628-150-4>.




