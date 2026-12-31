# Recognition of bounded induced-path convex geometries (2022)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every finite connected graph and integer $k\ge2$, the convexity defined by induced paths of length at most $k$ is a convex geometry if and only if the graph is chordal and this convexity coincides with full monophonic convexity. An ordinary graph-distance and clique-neighborhood test for this coincidence gives a polynomial-time recognition algorithm even when $k$ is part of the input. This answers both questions posed by Gutierrez, Protti, and Tondato.

## Original questions

Let $G$ be a finite connected simple undirected graph. A graph is chordal if it has no induced cycle of length at least four. A set of vertices is $\ell^k$-convex, for an integer $k\ge2$, if every induced path of length at most $k$ whose endpoints lie in the set is entirely contained in it. Length means the number of edges. Denote the family of such sets by $\mathcal L_k$, with hull of a set defined as the smallest member of $\mathcal L_k$ containing it. Write $\mathcal M$ for monophonic convexity, the corresponding family defined using all induced paths without a length bound.

In either convexity, a vertex of a convex set is extreme if deleting it leaves a convex set. A convexity is a convex geometry if every convex set is the hull of its extreme vertices.

[Gutierrez, Protti, and Tondato (2022), Section 5, p. 17 of the preprint](https://arxiv.org/pdf/2203.05588v1#page=17), ask:

> Characterizing $\ell^k$-convex geometries for $k\ge4$ is an interesting open question.

On [p. 18](https://arxiv.org/pdf/2203.05588v1#page=18) they also ask about

> Finding, if possible, an efficient recognition algorithm for $\ell^3$-convex geometries

The latter question is formulated in terms of testing the solved-gem condition of their Theorem 2 under the hypotheses of chordality and diameter at most three. The [subsequent survey (2025), after Theorem 23](https://arxiv.org/pdf/2203.15878v7#page=16) again leaves the arbitrary-$k$ characterization open.

## Characterization

Given vertices $a,b$, start from $C=\{a,b\}$. While there exist distinct nonadjacent $x,y\in C$ whose distance in the induced graph

$$G[(V(G)\setminus C)\cup\{x,y\}]$$

is at most $k$, choose a shortest $x$–$y$ path there and add its internal vertices to $C$. Denote the terminal set by $B_k(a,b)$. If $a=b$ it is the singleton $\{a\}$. Write $B_\infty(a,b)$ for the same procedure without the length bound.

**Theorem.** For every finite connected simple graph $G$ and integer $k\ge2$, the following are equivalent:

1. $\mathcal L_k$ is a convex geometry.
2. $G$ is chordal and $\mathcal L_k=\mathcal M$.
3. $G$ is chordal and, for every pair $a,b$, each component of $G-B_k(a,b)$ has a clique as its neighborhood in $B_k(a,b)$.
4. $G$ is chordal and $B_k(a,b)=B_\infty(a,b)$ for every pair $a,b$.

The empty set and singletons count as cliques. The condition in (3) is a polynomial-time graph-only recognition test, uniformly in $k$.

### Proof

*The shortest-excursion procedure.* Every chosen shortest path is induced in $G$, since a chord would shorten it in the displayed induced graph. Its endpoints are nonadjacent, so its interior is nonempty and outside $C$. Thus every expansion stays inside the $\mathcal L_k$-hull of the starting set.

Conversely, if $C$ is not $\mathcal L_k$-convex, consider an induced path of length at most $k$ whose endpoints lie in $C$ but which leaves $C$. Take a maximal nonempty run of vertices outside $C$ on this path. Its flanking endpoints $x,y$ are distinct nonadjacent members of $C$, because the original path was induced and the run is nonempty. The subpath is contained in $G[(V(G)\setminus C)\cup\{x,y\}]$ and has length at most $k$. Hence the procedure cannot stop at a nonconvex set. Each expansion strictly increases $C$, so it terminates. The terminal convex set is contained in the hull of the starting set, hence equals it. The argument works for arbitrary initial subsets, not only pairs; it proves independence of all choices.

Omitting the bound gives the $\mathcal M$-hull. For a graph on $n$ vertices this is equivalent to a cap of $\max\{2,n-1\}$.

*Extreme vertices.* A vertex of an induced subgraph is simplicial if its neighbors in the subgraph form a clique. If $v$ is a nonsimplicial vertex of an $\mathcal L_k$-convex set $S$, its two nonadjacent neighbors in $S$ form an induced path of length two through $v$. Since $k\ge2$, deleting $v$ violates convexity. Conversely, a simplicial vertex cannot be internal to any induced path in $G[S]$. Every relevant path with endpoints in $S$ stays there, so deleting such a vertex preserves convexity. Thus the extreme vertices of $S$ are exactly the simplicial vertices of $G[S]$, as observed in the original paper ([p. 5](https://arxiv.org/pdf/2203.05588v1#page=5)). The same proof applies to $\mathcal M$-convex sets.

*Necessity of coincidence.* Every $\mathcal M$-convex set is $\mathcal L_k$-convex. Suppose that $S$ is $\mathcal L_k$-convex but not $\mathcal M$-convex. Let $T$ be its $\mathcal M$-hull. Then $S\subsetneq T$, and $T$ is convex for both convexities. Every simplicial vertex of $G[T]$ lies in $S$: otherwise deleting it gives a smaller $\mathcal M$-convex superset of $S$, contradicting minimality of $T$.

Thus every $\mathcal L_k$-extreme vertex of $T$ belongs to $S$. The $\mathcal L_k$-hull of these vertices is contained in $S$, strictly smaller than $T$. This contradicts the defining property of a convex geometry. Hence (1) implies $\mathcal L_k=\mathcal M$. The [classical theorem of Farber and Jamison (1986)](https://doi.org/10.1137/0607049) states that $\mathcal M$ is a convex geometry exactly on chordal graphs. This proves (1) implies (2), and (2) implies (1).

*Clique neighborhoods.* A set $C$ is $\mathcal M$-convex if and only if every connected component $D$ of $G-C$ has $N_G(D)\cap C$ a clique, where $N_G(D)$ denotes the vertices outside $D$ adjacent to a vertex of $D$. This is the known monophonic convexity criterion of [Dourado, Protti, and Szwarcfiter (2010), Section 2](https://doi.org/10.1016/j.dam.2009.11.016).

If that neighborhood contains nonadjacent $x,y$, there is a path from $x$ to $y$ with interior in $D$. A shortest such path is induced, has nonempty interior, and leaves $C$. Conversely, any induced path from $C$ to $C$ that leaves $C$ has a maximal nonempty outside run in a single component $D$; its flanking endpoints give nonadjacent members of $N_G(D)\cap C$.

*Reduction to pairs.* Under (2), each pair hull $B_k(a,b)$ is $\mathcal M$-convex, so (3) holds. Conversely, suppose every pair hull passes the clique criterion. For each $\mathcal L_k$-convex set $S$ and $a,b\in S$, minimality gives $B_k(a,b)\subseteq S$. Since this pair hull is $\mathcal M$-convex and contains $a,b$, it contains every induced $a$–$b$ path. Each such path lies in $S$. This holds for all pairs, so $S$ is $\mathcal M$-convex and $\mathcal L_k=\mathcal M$. This proves (3) implies (2).

Finally, $B_k(a,b)$ is $\mathcal M$-convex exactly when it equals $B_\infty(a,b)$. If it is $\mathcal M$-convex, the $\mathcal M$-hull of the pair is contained in it, while the $\mathcal L_k$-hull is always contained in the $\mathcal M$-hull. Conversely, $B_\infty(a,b)$ is $\mathcal M$-convex. This gives (4).

There is also a short elementary argument for the chordal input. If $G$ contains an induced cycle of length at least four, its monophonic hull has no simplicial vertices: each original cycle vertex retains two nonadjacent cycle neighbors, and every added internal vertex of a shortest excursion retains two nonadjacent neighbors in the hull. Thus the nonempty hull cannot be generated by its extreme vertices. Conversely suppose $G$ is chordal and $S$ is monophonic-convex. Let $E$ be the simplicial vertices of $G[S]$, and $U$ the monophonic hull of $E$ in that graph. If $U$ is proper, choose an outside component $D$. Its neighborhood in $U$ is a clique by the clique-neighborhood criterion. The induced chordal graph on $D$ and this neighborhood has a simplicial vertex in $D$: if complete, every vertex is simplicial; otherwise use [Dirac's theorem of two nonadjacent simplicial vertices](https://doi.org/10.1007/BF02992776), at most one in the clique neighborhood. This vertex has no neighbors elsewhere in $G[S]$ by the definition of component. It is therefore in $E\subseteq U$, a contradiction. So $U=S$. All induced paths in $G[S]$ are induced in $G$, and all induced paths of $G$ between vertices of $S$ stay in $G[S]$.

## Recognition algorithm and certificates

Test chordality, then construct $B_k(a,b)$ for all unordered pairs. For each terminal pair hull, find the components of its complement and check that their neighborhoods in the hull are cliques. Accept if and only if all tests pass.

Let $n=|V(G)|$ and use an adjacency matrix. Chordality testing by successive simplicial elimination takes $O(n^4)$ time. Each pair hull takes at most $n$ successful expansions and one final unsuccessful scan. There are $O(n^2)$ candidate nonadjacent endpoint pairs per scan, with a breadth-first search in the induced auxiliary graph costing $O(n^2)$ per pair. Hence each initial pair costs $O(n^5)$ time and there are $O(n^2)$ initial pairs. Component and clique tests at each terminal pair take at most $O(n^3)$ time. This gives an overall bound of $O(n^7)$.

Alternatively one breadth-first search per $x\in C$ suffices, with all other vertices of $C$ treated as absorbing terminals. This gives $O(n^6)$ time overall. The bounds are not claimed optimal. Since $k$ may be capped at $\max\{2,n-1\}$, they are polynomial in graph size and the binary input length of $k$.

For a rejected chordal graph, a failing pair gives $S=B_k(a,b)$ and its strictly larger monophonic hull $T=B_\infty(a,b)$. By the necessity argument, $T$ is a closed set not generated by its extreme vertices. For a nonchordal graph, an induced cycle of length at least four gives its monophonic hull, a nonempty closed set with no extreme vertices.

For $k=3$, the theorem supplies a polynomial-time equivalent test for the source's solved-gem condition under chordality and diameter at most three. It also recovers the known necessary diameter bound: if two vertices are farther apart than $k$, their bounded hull consists only of those vertices but the monophonic hull contains an induced path between them. The least admissible $k$ on a chordal graph can be found by binary search over $2,\ldots,\max\{2,n-1\}$, using monotonicity of $\mathcal L_k$ toward $\mathcal M$.

## Related Work

The results for $k=2,3$ and the necessary chordality and diameter conditions for general $k$ are due to [Gutierrez, Protti, and Tondato (2023)](https://doi.org/10.1016/j.disc.2022.113133). Their extreme-vertex observation and the classical characterization of chordal graphs by monophonic convex geometries ([Farber and Jamison, 1986](https://doi.org/10.1137/0607049)) are inputs to the coincidence argument. Determination of a path convexity by its pair hulls is a general feature of such convexities; see [Dourado, Rautenbach, and Schäfer (2011)](https://doi.org/10.1016/j.disc.2010.12.024). The clique-neighborhood criterion and the polynomial shortest-excursion method for unbounded monophonic hulls are due to [Dourado, Protti, and Szwarcfiter (2010), Section 2 and Theorem 4.1](https://doi.org/10.1016/j.dam.2009.11.016).

The bounded-induced-path family already appeared in the path-convexity framework of [Thompson et al. (2022), Tables 4–5 of the preprint](https://arxiv.org/pdf/1702.06112v2#page=17). Their Theorem 8 and Corollary 9 give polynomial convex-hull computation for fixed length bounds by path enumeration. The shortest-excursion test here instead permits a bound supplied in binary and, combined with equality with monophonic convexity, gives polynomial recognition of convex geometries. This computes hulls, not single-step monophonic intervals or minimum hull numbers.

[Gutierrez and Tondato (2024), Theorem 7](https://doi.org/10.7151/dmgt.2475), characterize chordal graphs through walk domination for induced paths and paths of length at most two or three. Walk domination asks for adjacency to internal vertices of another walk, or membership in it, rather than containment in its convex hull. Their results and the later walk-domination study of [Chen, Ma, and Ye (2026)](https://doi.org/10.21136/CMJ.2026.0444-25) address this distinct relationship.

The survey of [Dourado et al. (2025)](https://doi.org/10.1016/j.dam.2024.09.010) reiterates the arbitrary-$k$ question. Recent work on weighted monophonic-convex optimization ([Zhang, Fang, and Su, 2026](https://arxiv.org/abs/2612.22162v1)) deals with full monophonic convexity rather than recognition at a bounded path length. [Araújo et al. (2026)](https://arxiv.org/abs/2606.24707v1) study recognition problems for oriented graphs and directed paths, a different setting from the undirected one here.

## AI Usage

OpenAI Dot developed the characterization and the shortest-excursion recognition algorithm, wrote the proof, and examined the original questions and related literature.

## AI Reviewers

An independent OpenAI Dot agent checked the mathematical proof, graph algorithm and complexity, original question scopes and related work. The review also compared the criterion with direct enumeration on small graphs. This was an AI review, not a human peer review or a Lean formalization.

## References

[Full bibliography](refs.bib).
