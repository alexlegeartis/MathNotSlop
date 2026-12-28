# The arboricity ratio need not approach three at two-thirds minimum degree (2007)

Alexey Kravatskiy, 28 December 2026

## Abstract
We construct connected regular graphs with minimum degree exactly two-thirds of their order and arboricity-to-thickness ratio at most $8/3+o(1)$. This disproves the second explicit threshold proposed by West in 2007/2008, even after weakening the conjectured error to $o(1)$.

## Question
The arboricity $\Upsilon(G)$ of a finite simple graph is the minimum number of forests covering its edges; its thickness $\theta(G)$ is the minimum number of planar graphs covering its edges. West introduced the ratio $r(G)=\Upsilon(G)/\theta(G)$ in the 2007 REGS report [west2007, p. 3](https://dwest.web.illinois.edu/regs/07rpt.pdf) and gave two explicit threshold questions on the 2008 problem page [west2008](https://www.dwest.web.illinois.edu/regs/arbrat.html). The second asks whether the degree ratio $\delta(G)/|V(G)|\ge 2/3$ guarantees $r(G)\ge 3-o(n^{-1})$ as the order $n$ tends to infinity. We disprove even the weaker conclusion $r(G)\ge3-o(1)$.

## A regular counterexample family
**Theorem.** There are connected regular graphs $G_m$ of order $6m$ and degree $4m$, for every positive even integer $m$, such that
$$
 \Upsilon(G_m)=2m+1,\qquad
 \theta(G_m)\ge \frac{9m^2}{12m-4}.
$$
In particular $\limsup_{m\to\infty,\ m\ {\rm even}} r(G_m)\le8/3<3$.

*Proof.*
Start with the complete bipartite graph $K_{3m,3m}$ with parts $A,B$. Label each part by the residues modulo $3m$. Within each part, join a residue to the residues with differences $\pm j$ for $1\le j\le m/2$. These are exactly $m$ distinct neighbors at each vertex. Together with the $3m$ neighbors in the opposite part, each vertex has degree $4m$, so the degree ratio is exactly $2/3$.

By Nash-Williams's forest decomposition theorem [nashwilliams1964](https://doi.org/10.1112/jlms/s1-39.1.12),
$$
\Upsilon(G_m)=\max_{\substack{H\subseteq G_m\\ |V(H)|\ge2}}
\left\lceil\frac{|E(H)|}{|V(H)|-1}\right\rceil .
$$
For a subgraph on $s\ge2$ vertices, simplicity and maximum degree give
$$
 \frac{|E(H)|}{s-1}\le\min\left(\frac{s}{2},\frac{2ms}{s-1}\right)
 \le 2m+\frac12.
$$
The last inequality follows by using the first term for $s\le4m+1$ and the second for $s\ge4m+1$. The ceiling is at most $2m+1$. The whole graph has $12m^2$ edges, and $12m^2/(6m-1)>2m$, giving equality.

In any planar edge cover of $G_m$, retain only the edges between $A$ and $B$ in each layer. Each resulting graph is planar and bipartite on at most $6m$ vertices, hence has at most $12m-4$ edges. This is the classical Euler bound for simple bipartite planar graphs: for a connected component on at least three vertices, counting face-boundary lengths at least four in Euler's formula gives at most $2v-4$ edges (the acyclic case follows from $e\le v-1$); components can also be joined by bridges in the plane, adding edges and preserving bipartiteness by exchanging the two colors of a component. Isolated vertices may be added to make the order $6m$.

The $9m^2$ edges between the two parts must all be covered. Even if layers overlap, their number is at least $9m^2/(12m-4)$. Therefore
$$
 r(G_m)\le\frac{(2m+1)(12m-4)}{9m^2}
 =\frac83+\frac4{9m}-\frac4{9m^2}.
$$
This stays a positive distance below $3$ in the limit and proves the theorem. □

## Related Work
The construction exploits a complete bipartite subgraph as a thickness obstruction while maintaining low arboricity through regularity. Both the forest decomposition theorem and the bipartite planar bound are classical. Beasley [beasley2026](https://doi.org/10.5281/zenodo.22307184) uses a related triangle-free subgraph obstruction in the different setting of biplanarity and inflated cycles.

We answer only the explicitly posed two-thirds threshold. The first example's printed precision $2-o(n^{-1})$ at degree ratio $1/2$ already fails by classical rounding of the thickness of $K_{4m,4m}$: its arboricity is $2m+1$ and its thickness is $m+1$, giving $2-1/(m+1)$. No new claim is made for that example or for the optimal lower-bound function at arbitrary degree ratios. The proof does not determine the exact thickness of $G_m$ or assert that $8/3$ is the optimum.


## AI Usage
OpenAI Dot developed the regular graph construction and the density-bound argument.

## AI Reviewers
An independent OpenAI Dot reviewer checked the exact organizer source, the forest and planar edge bounds, and the scope and priority of the result. No human or Lean review is claimed.
