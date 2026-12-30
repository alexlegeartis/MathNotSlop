# Bridgeless regular graphs with no central-matching path decomposition (2009)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

For every odd integer $d\geq5$, there is a simple, $2$-edge-connected $d$-regular graph with a perfect matching for which no decomposition into simple paths of length $d$ has its middle edges forming a perfect matching. The counterexamples answer Favaron–Genest–Kouider's Problem 5 negatively in every odd degree greater than three. Their original examples with bridges are the starting point: arranging odd vertex sets around a cycle preserves the required matching edges while eliminating all bridges.

## Question

A $d$-path decomposition ($d$-PD) partitions the edges of a graph into simple paths of $d$ edges. For $d=2k+1$, the middle edge of each path has type $0$, and the other edges have types $1,\ldots,k$ according to their distance along that path from the middle edge. A $1$-factor is a perfect matching.

Favaron, Genest and Kouider, in their paper *Regular Path Decompositions of Odd Regular Graphs* (online 15 May 2009, print 2010), ask in §6, Problem 5, printed p. 128:

> Does every 2-edge-connected simple odd $d$-regular graph with a 1-factor admit a $d$-PD such that the edges of type 0 form a 1-factor?

[Journal article](https://doi.org/10.1002/jgt.20413) · [Author's full-text copy](https://www.academia.edu/25437460/Regular_path_decompositions_of_odd_regular_graphs)

Their Figure 4 (p. 121) already gives examples in which no perfect matching is extendable to such a decomposition, but these examples have bridges. We retain their matching obstruction in a bridgeless graph.

## Theorem

For every odd integer $d=2k+1\geq5$ there is a connected, simple, bridgeless $d$-regular graph admitting a perfect matching, but no $d$-PD whose middle edges form a perfect matching.

## Construction

Begin with vertices $u,v$ and the edge $uv$. For each of these vertices take $k$ disjoint copies of $K_d$. In each copy distinguish two vertices $p,q$, and join both to its corresponding central vertex ($u$ or $v$). This is the core of Favaron–Genest–Kouider's Figure 4. Every other vertex of a core clique needs one additional incident edge; call these the ordinary vertices. Label them $w_0,\ldots,w_{L-1}$ in any order, where

$$
L=(d-1)(d-2).
$$

All indices are cyclic modulo $L$.

1. For each $i$, take a graph $H_i$ on $d+2$ vertices with distinguished vertices $x_i,a_i,b_i$ and a set $C_i$ of $d-1$ other vertices. Its edges are those of $K_{d+2}$ except for the three edges of the triangle $x_ia_ib_i$ and the edges of a perfect matching on $C_i$. Add $w_ix_i$.
2. Introduce a vertex $s_i$ for each $i$ and add $s_ia_i$ and $s_ib_{i+1}$. These links arrange the graphs $H_i$ in a ring.
3. For each $i$, take a graph $Q_i$ on $d+2$ vertices. Start with $K_{d+2}$, delete the edges of a path on $d$ vertices, and delete the edge between the two remaining vertices. Mark the $d-2$ internal vertices of the deleted path and join each of them to $s_i$.

All introduced vertex sets are disjoint, and the specified edges are the only edges between them. The resulting graph $G$ is simple and has

$$
N=2+d(d-1)+L(2d+5)
$$

vertices.

### Regularity and connectivity

The central vertices have degree $1+2k=d$. In a core clique every vertex has $d-1$ internal neighbors and one external neighbor. In $H_i$, the three distinguished vertices have internal degree $d-1$ and one external neighbor; the other vertices have internal degree $d$. In $Q_i$, the marked vertices have internal degree $d-1$ and the remaining four have internal degree $d$. Each marked vertex receives exactly one edge from $s_i$, and $s_i$ has two ring neighbors and $d-2$ neighbors in $Q_i$. Thus $G$ is $d$-regular.

Each of $H_i$ and $Q_i$ has minimum internal degree at least $d-1$ on $d+2$ vertices, so it is connected: every component would have at least $d$ vertices and $2d>d+2$. Every internal edge lies on a triangle, since its endpoints have at least $d-2$ neighbors each among the $d$ other vertices, hence at least $d-4>0$ common neighbors. Edges inside the core cliques are also on triangles.

Choose in each $H_i$ a simple path from $a_i$ to $b_i$. These paths and the two ring links at each $s_i$ form one cycle through all $H_i$ and $s_i$. Thus the ring links are not bridges. To bypass a connector $w_ix_i$, use a different ordinary vertex of its clique, the connector into that other $H$ graph, and the connected ring to reach $x_i$. The two edges from a clique to a central vertex belong to the triangle through $p,q$. The edge $uv$ has an alternative path through a clique attached to $u$, the ring and a clique attached to $v$. Finally, for an edge from $s_i$ to $Q_i$, a different marked vertex and a path inside the connected $Q_i$ give a bypass because $d-2\geq3$.

The same arguments show that the entire graph is connected. Every edge is nonbridging, establishing $2$-edge-connectivity.

### Perfect matchings

Let $M$ be any perfect matching of $G$. A cut of an odd vertex set has an odd number of matching edges. Since $Q_i$ has odd order and its only external neighbor is $s_i$, exactly one matching edge joins $s_i$ to $Q_i$. Neither ring link at $s_i$ can therefore belong to $M$.

The graph $H_i$ has odd order too. Of its three exterior edges, the two to the ring are forbidden, so $w_ix_i\in M$. Thus every ordinary vertex of a core clique is matched outside it. The remaining two vertices $p,q$ cannot both match to their common central neighbor; nor can just one do so, since the other would have no available partner. Hence $pq\in M$ in every clique and necessarily $uv\in M$.

These statements are nonvacuous. Include $uv$, all $pq$ edges and all $w_ix_i$ connectors in a matching. For each $i$, the graph $H_i-x_i$ is $K_{d+1}$ minus a perfect matching. Enumerate the removed pairs $(r_j,t_j)$ cyclically and instead match $r_j$ to $t_{j+1}$. This covers $H_i-x_i$.

Choose a marked vertex $z_i$ of each $Q_i$ and add $s_iz_i$. The graph $Q_i-z_i$ has $d+1$ vertices and minimum degree at least $d-2\geq(d+1)/2$. Any graph on $2m$ vertices of minimum degree at least $m$ has a perfect matching. Indeed, if a maximum matching leaves vertices $x,y$ unmatched, they are nonadjacent and all their neighbors are matched. Each matching edge contributes at most two incidences with $x,y$, since three or four incidences would yield an augmenting path of length three. Consequently their combined degree is at most $2m-2$, a contradiction. This supplies a perfect matching of each $Q_i-z_i$ and completes a perfect matching of $G$.

## Obstruction to a central-matching decomposition

Suppose that a $d$-PD of $G$ exists with its middle edges forming a perfect matching $M$. The total number of paths is $N/2$. Every vertex has odd degree, so it is an endpoint of an odd positive number of paths. As there are $N$ endpoint occurrences altogether, every vertex is an endpoint exactly once.

We reproduce the relevant cut argument from Favaron–Genest–Kouider's Theorem 3 and Corollary 1 (p. 120). Remove the middle edge of each path. The resulting two halfpaths of length $k$ are oriented from their ends of the middle edge towards the original path endpoints. Each vertex occurs precisely once as a halfpath origin and once as a terminal vertex. It has $2k$ incident edges in all halfpaths combined and therefore occurs internally $k-1$ times.

For a vertex set $S$, write $\chi$ for its indicator. On a directed halfpath $z_0,\ldots,z_k$,

$$
\sum_{j=1}^k(\chi(z_{j-1})-\chi(z_j))=\chi(z_0)-\chi(z_k)
$$

and

$$
\sum_{j=1}^kj(\chi(z_{j-1})-\chi(z_j))
=\sum_{j=0}^{k-1}\chi(z_j)-k\chi(z_k).
$$

Both right sides sum to zero over all halfpaths, because each vertex originates and terminates one halfpath and occurs exactly $k$ times in nonterminal positions. The left sides count the edges outside $M$ crossing the cut of $S$, with signs determined by orientation in the first identity and additional weights equal to the edge types in the second. Hence, if precisely two edges outside $M$ cross a cut, they have opposite orientations and the same type.

For any core clique, its two exterior edges outside $M$ are the edges from $p,q$ to the corresponding central vertex. They have a common type $t$. If $t\geq2$, consider the path of the decomposition whose middle edge is $pq$. It cannot contain another matching edge, since every edge of $M$ is the middle edge of a different path. Its only remaining possible exits from the clique are the two exterior edges at $p,q$. But simplicity means that any edge of this path incident to $p$ or $q$, other than $pq$, has type 1. Neither exit can therefore occur if $t\geq2$. The path stays inside a clique of only $d$ vertices, impossible for a simple $d$-edge path. Thus $t=1$.

Every edge at $u$ other than the matching edge $uv$ is of type 1. Yet $u$ is the endpoint of exactly one path and its incident edge on that path has type $k\geq2$. This contradiction proves the theorem.

## Related Work

The positive cubic result is classical (Kotzig; see [Favaron–Genest–Kouider, Proposition 2 and p. 117](https://doi.org/10.1002/jgt.20413) and [Häggkvist–Johansson (2004), §1](https://doi.org/10.1016/j.disc.2003.11.017)). Indeed, for any perfect matching $M$ in a simple cubic graph, consistently orient every cycle of the $2$-factor $G-M$. For each edge $xy\in M$, append the respective outgoing cycle edges at $x,y$. The four vertices of the resulting path are distinct: the outer endpoints are distinct by indegree one, and neither can be an opposite middle vertex since the graph is simple and the cycle edges are disjoint from $M$. These paths partition the edges with middle edges $M$. In degree one there is no nonempty connected bridgeless example.

The original paper's Figure 3 excludes extension of a given perfect matching; Figure 4 excludes extension of every perfect matching by using forced matching edges in a graph with bridges. Our core and its path-decomposition obstruction are theirs; the new part is the ring of odd graphs and the additional odd sets attached at its connecting vertices. These force the same matching edges in every perfect matching without introducing bridges.

Several subsequent results concern positive decompositions on other graph classes. The original paper's Theorem 6 and Corollary give sufficient conditions for extension of a matching in degree five. [Botler, Mota and Wakabayashi (2015)](https://doi.org/10.1016/j.disc.2015.04.018) prove five-edge path decomposition existence for triangle-free $5$-regular graphs admitting a perfect matching. [Botler et al. (2017)](https://doi.org/10.1016/j.ejc.2017.06.011) study prescribed girth. [Botler and Hoffmann (2022)](https://doi.org/10.1016/j.disc.2022.112906) prove exact decompositions for regular graphs containing particular spanning Cayley graphs ([arXiv:2012.05145v1](https://arxiv.org/abs/2012.05145v1)). [Chu, Fan, Hong and Zhou (2024), Theorem 2.2, p. 1791](https://www.sciengine.com/cfs/files/pdfs/view/1674-7216/9A038B7537554B7284033EDD2D967FFB.pdf#page=5) prove a decomposition theorem for $5$-regular graphs admitting a perfect matching when no triangle and quadrangle have an edge in common. Our core cliques do not satisfy these short-cycle exclusions. [Montgomery et al. (2025), Problem 1.1 and Theorem 1.2](https://doi.org/10.1112/jlms.70269) give an approximate solution of the general prescribed-length path decomposition problem ([arXiv:2406.02514v1](https://arxiv.org/abs/2406.02514v1)).

The requirement that the middle edges form a perfect matching is essential to our obstruction. We do not decide whether the constructed graphs admit ordinary $d$-PDs, nor make any assertion about the planar conjecture or other connectivity assumptions.

## AI Usage

OpenAI Dot led the research, including the construction, proof, literature search and preparation of this note.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the original problem, the graph construction, the general proof and related literature. This is not human peer review or formal verification.
