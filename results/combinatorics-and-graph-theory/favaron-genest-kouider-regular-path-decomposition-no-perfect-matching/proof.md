# Regular graphs admitting exact-length path decompositions without perfect matchings (2009)

Favaron, Genest and Kouider asked for a $d$-regular graph without a perfect matching that admits an edge decomposition into paths of length $d$, for each odd $d\ge 7$. We answer this question by proving a degree-raising lemma. Starting from a decomposition at odd degree $d$, we enlarge the graph within the components of a fixed Tutte obstruction, then add a suitably chosen 2-factor to extend every path by two edges. The obstruction to a perfect matching is preserved. The published degree-five example therefore yields examples at every larger odd degree.

## The question

In a finite simple $d$-regular graph, a $d$-path decomposition is a partition of the edges into simple paths, each with $d$ edges. A perfect matching (or 1-factor) is a collection of disjoint edges covering all vertices. Favaron, Genest and Kouider [@fgk2009, Section 5, p. 123, Fig. 7] gave a 5-regular graph with a 5-path decomposition but no perfect matching. In [@fgk2009, Section 6, p. 127, Problem 3] they asked for the analogous construction at every odd degree $d\ge 7$. McKay explicitly reiterated this question in 2012 [@mckay2012].

**Theorem.**
For every odd $d\ge 7$, there exists a finite simple $d$-regular graph that has a $d$-path decomposition but no perfect matching.


We prove the following induction step.

**Lemma.**
Let $d\ge 3$ be odd. If a finite simple $d$-regular graph admits a $d$-path decomposition but has no perfect matching, then a finite simple $(d+2)$-regular graph exists with the corresponding properties.


**Proof.**
Let $G$ be the given graph, and let $\mathcal P$ be its path decomposition. If $G$ has $n$ vertices, then it has $nd/2$ edges, so $\mathcal P$ consists of $n/2$ paths. Each vertex is incident to an odd number of edges, and each path contributes two incident edges at an interior vertex. Hence every vertex is an endpoint of at least one path. Since there are precisely $n$ endpoint incidences in total, every vertex is an endpoint of exactly one path and belongs to exactly $(d+1)/2$ paths. Denote by $Q_v$ the unique path having $v$ as an endpoint.

### Enlarging the graph.
By Tutte's 1-factor theorem [@tutte1947], there exists $S\subseteq V(G)$ such that the induced graph $G-S$ has more odd-order connected components than $|S|$. Fix such a set. We enlarge each component of $G-S$ by an even number of vertices, retaining the regularity and the path decomposition and leaving $S$ fixed.

The complete graph on $d+1=2m$ vertices has a decomposition into Hamilton paths, a classical Walecki construction. Label its vertices by the residues modulo $2m$ and for $x=0,\ldots,m-1$ take the paths
$$
 x,\ x-1,\ x+1,\ x-2,\ x+2,\ \ldots,\
 x-(m-1),\ x+(m-1),\ x-m .
$$
Each visits all residues once. Its edges alternately have endpoint sums $2x-1$ and $2x$ modulo $2m$, with $m$ and $m-1$ edges respectively. There are exactly $m$ unordered distinct-vertex pairs with each fixed odd sum and $m-1$ with each fixed even sum. The $2m$ sums of these paths are distinct, so the paths partition the edges of the complete graph.

Let $C$ be any component of $G-S$. Choose an edge $ab$ with at least one endpoint in $C$; the other is in $C$ or $S$. Such an edge exists because $d>0$. Orient its path, written $v_0,\dots,v_d$, so that $a=v_{i-1}$, $b=v_i$, for some $1\le i\le d$. Take a fresh disjoint $K_{d+1}$ and its Hamilton path decomposition, and choose one path $w_0,\dots,w_d$. Replace the two paths by
$$
\begin{aligned}
 v_0,\dots,v_{i-1},w_i,\dots,w_d,\\
 w_0,\dots,w_{i-1},v_i,\dots,v_d .
\end{aligned}
$$
Equivalently, delete $ab$ and $w_{i-1}w_i$, and add $aw_i$ and $w_{i-1}b$. The new paths are simple because their portions come from disjoint vertex sets; they each have $d$ edges. The two new edges are distinct and were absent, and each affected vertex loses one edge and gains one. Thus regularity, simplicity and the decomposition are preserved.

The fresh clique minus the deleted edge is connected. If $ab$ was internal to $C$, any parts of $C$ separated by its deletion are reconnected through this clique. If $ab$ joined $C$ to $S$, exactly one new edge joins $C$ to the clique, and the other joins the clique to $S$. In either case $C$ is enlarged by $d+1$ vertices while all other components of $G-S$ remain unchanged. As $d+1$ is even, the number of odd components does not change.

Repeat this operation until every component of $G-S$ has at least $6d+4$ vertices. The same $S$ still certifies the absence of a perfect matching. Write $G,\mathcal P,Q_v$ for the enlarged graph, its decomposition and its endpoint paths, respectively.

### Raising the degree.
We want to add two edges to the degree of every vertex and use one at each endpoint of every old path. Define a forbidden graph $F$ on $V(G)$: distinct vertices $u,v$ are adjacent whenever they are adjacent in $G$, or $u\in V(Q_v)$, or $v\in V(Q_u)$.

For fixed $v$, at most $d$ forbidden neighbors arise from adjacency in $G$, at most $d$ from membership in $Q_v$, and at most $d+1$ from the last condition: $v$ belongs to $(d+1)/2$ paths, each with two endpoints. Thus
$$
 \Delta(F)\le 3d+1.
$$
Partition $V(G)$ into groups, one for each component of $G-S$, placing every vertex of $S$ into one chosen group. Each group has $N\ge6d+4$ vertices. On each group the complement of the induced forbidden graph has minimum degree at least
$$
 N-1-(3d+1)=N-3d-2\ge N/2.
$$
By Dirac's theorem [@dirac1952], it has a Hamilton cycle. These vertex-disjoint cycles form a spanning 2-factor $H$, with no edge in common with $G$. Orient the cycles consistently and let $\sigma(v)$ be the successor of $v$. The map $\sigma$ is a permutation of all the vertices.

Add the edges of $H$ to $G$. For each old path $Q$ with endpoints $u,v$, extend it by $u\sigma(u)$ at one end and $v\sigma(v)$ at the other. The two successors are distinct because $\sigma$ is injective, and neither is in $Q$ by the definition of allowed edges. Consequently the new path is simple and has exactly $d+2$ edges.

Every original edge remains on exactly one path, and every new edge is the unique outgoing cycle edge of an endpoint of exactly one original path. Thus the extended paths partition the edges of the new simple $(d+2)$-regular graph.

Finally, every new edge lies within a group, so after deleting $S$ none joins different components of the old $G-S$. Those components remain connected because their old edges remain. Their vertex sets, hence their parities, are unchanged. The fixed Tutte obstruction remains valid, and the new graph has no perfect matching.
$\square$

Starting from the degree-five example of Favaron, Genest and Kouider [@fgk2009, Fig. 7], repeated application of the lemma proves the theorem.

## Related Work

The degree-five base is due to the authors of the question. Botler and Hoffmann [@bh2022, Corollary 3.1 and the collage construction, p. 4] use complete-graph path decompositions and a related switch of matching edges between two disjoint graphs to preserve centered path decompositions. Our switch is at arbitrary positions in the two paths, so it can also enlarge a specified component without increasing the order of the Tutte witness.

Results on path decompositions of regular graphs with a perfect matching or high girth, for example [@b2017; @bh2022], address a different sufficiency question. The approximate decomposition theorem of Montgomery et al. [@montgomery2025, Theorem 1.2] covers almost all edges by paths of approximately the specified length. It does not give the present exact examples without a perfect matching. The original article was checked through its accessible full-text reproduction and the publisher's bibliographic record; a publisher PDF was unavailable. The degree-five base is used as a known stated result. This proof answers Problem 3 only, not the general characterization or any other proposed problem in the article.

## AI Usage
OpenAI Dot developed the parity-preserving enlargement and degree-raising proof and prepared the exposition.

## AI Reviewers
A separate OpenAI Dot researcher independently reviewed the mathematical proof, the exact source question, and the related literature. No human peer review or proof-assistant verification is claimed.
