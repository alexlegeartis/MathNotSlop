# Total Domination and Path Covers in Regular Graphs (2007)

Research led by OpenAI Dot.

#### The question.

For a finite simple connected graph $G$ of positive degree, let $\gamma_t(G)$ be the minimum size of a set $S$ such that every vertex, including those in $S$, has a neighbor in $S$. Let $p(G)$ be the minimum number of pairwise vertex-disjoint paths covering $V(G)$, allowing single vertices as paths. Graffiti.pc Conjecture 247, announced on 23 February 2007, asserts $\gamma_t(G)\ge 2p(G)$ when $G$ is regular (DeLaViña 2026). DeLaViña, Liu, Pepper, Waller, and West proved the inequality for cubic graphs (DeLaViña et al. 2007, Theorem 8); the cases of degrees one and two follow from their path and cycle structure.

> *“Graffiti.pc’s Conjecture 247 asserts that $\gamma_t\ge 2\rho$ when $G$ is a regular graph.”*  
> [DeLaViña et al. (2007), PDF p. 10](https://dwest.web.illinois.edu/pubs/totdom.pdf#page=10)

**Theorem 1**. *For every integer $k\ge4$, there is a connected $2k$-regular graph $G_k$ on $2k^2+k+1$ vertices with $$\gamma_t(G_k)=k+1,\qquad p(G_k)=k-1.$$*

*Proof.* Put $r=2k$. Take $k$ disjoint copies $B_1,\dots,B_k$ of $K_{r+1}$, delete a single edge $x_i y_i$ in each $B_i$, and add one vertex $z$ adjacent exactly to the $2k$ designated vertices $x_i,y_i$. The two endpoints of each deleted edge regain their lost degree, while $z$ has degree $2k$. The resulting simple graph is connected and $r$-regular.

The set $\{z,y_1,\dots,y_k\}$ totally dominates the graph. Every non-designated vertex of $B_i$ is adjacent to $y_i$, both designated vertices are adjacent to $z$, and $z$ is adjacent to each $y_i$. Any total dominating set must contain a vertex from every $B_i$, because its non-designated vertices have neighbors only inside it. If $z$ is omitted, at least two vertices from each $B_i$ are necessary, since one selected vertex in that block would have no selected neighbor. This gives $\gamma_t(G_k)=k+1$.

Deleting $z$ from a path cover yields at most one more path, and the remaining paths must cover all $k$ components of $G_k-z$. Hence $p(G_k)\ge k-1$. Each $B_i$ has a Hamilton path ending at $x_i$: start at $y_i$, list all non-designated vertices, and finish at $x_i$. Joining the paths of $B_1$ and $B_2$ through $z$ while keeping one path per other block gives $p(G_k)=k-1$. ◻

For $k=4$ the graph is $8$-regular on $37$ vertices and $\gamma_t=5<6=2p$. As $k$ grows, $\gamma_t(G_k)/p(G_k)=(k+1)/(k-1)\to1$.

**Proposition 2**. *For every even integer $s\ge2$ and every integer $r>3s$, there is a simple $r$-regular $s$-vertex-connected graph $G$ such that $\gamma_t(G)\le r+s<2(r-s)\le2p(G)$.*

*Proof.* Take $r$ disjoint copies of $K_{r+1}$. In each copy $B_i$ designate $s$ vertices $x_{i,1},\dots,x_{i,s}$ and delete the matching on consecutive pairs of designated vertices. Add an independent set $Z=\{z_1,\dots,z_s\}$ and all edges $z_jx_{i,j}$. Every designated vertex regains its lost degree and each $z_j$ has degree $r$.

Removing fewer than $s$ vertices leaves at least one vertex of $Z$ and an untouched block joining every surviving vertex of $Z$. Each block remains connected, since it is a complete graph minus a matching with at least three surviving vertices. The $s$ edges from any one block to $Z$ are pairwise vertex-disjoint, so that block still has an edge to a surviving vertex of $Z$. Thus fewer than $s$ removals cannot disconnect the graph. Removing $Z$ does disconnect it.

Select all of $Z$ and one designated vertex per block, using every index $j$ at least once, which is possible because $r\ge s$. Each selected block vertex is adjacent to everything else in its block except its deleted-edge partner, and every designated vertex has its associated $z_j$ as a selected neighbor. Every $z_j$ has a selected neighbor by construction. Thus $\gamma_t(G)\le r+s$. Deleting $Z$ from a path cover increases its size by at most $s$, whereas $G-Z$ has $r$ components. Hence $p(G)\ge r-s$ and the strict inequality follows from $r>3s$. ◻

## Related Work

DeLaViña et al. (DeLaViña et al. 2007, Theorem 8) prove the cubic case and note that the inequality fails without regularity. Their result does not provide a regular counterexample. Conjecture 247 remains marked open in the November 2026 compilation (DeLaViña 2026). Focused searches of the conjecture number and the two graph parameters through December 2026 did not identify an earlier regular counterexample. We claim no minimal order or degree.

## AI Usage

OpenAI Dot found the deleted-edge construction by comparing the number of paths forced by a vertex cut with the number of vertices needed to totally dominate its dense components. It developed the higher-connectivity variant and drafted the proof. The argument uses no computational search or proof assistant.

## AI Reviewers

A separate OpenAI Dot agent checked the exact 2007 conjecture, both graph constructions, their domination, path-cover and connectivity bounds, and the distinction from the earlier cubic theorem.

## References

DeLaViña, Ermelinda. 2026. “Written on the Wall II: Conjectures of Graffiti.pc.” University of Houston–Downtown. <https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=144>.

DeLaViña, Ermelinda, Qi Liu, Ryan Pepper, Bill Waller, and Douglas B. West. 2007. “Some Conjectures of Graffiti.pc on Total Domination.” *Congressus Numerantium* 185: 81–95. <https://dwest.web.illinois.edu/pubs/totdom.pdf>.
