> Construct a bijection between the maximal simplices of a regular unimodular triangulation of the path polytope and Poupard’s binary trees. *[Develin and Sullivant, after Corollary 5.7, p. 23](https://arxiv.org/pdf/math/0308280#page=23) (Develin and Sullivant 2003)*

We use any pulling triangulation starting at the all-one assignment. Poupard’s objects are increasing full binary trees on $2n-1$ labels, ordered by larger descendant maximum on the left, or equivalently with unordered children.

# The lattice and the canonical triangulations

For $n\ge1$, let $P_n\subset\mathbb R^{2n-1}$ be the convex hull of all bit assignments $s\in\{0,1\}^n$ represented by $p_k=s_k,\ q_k=s_ks_{k+1}$ in vertex- and edge-marginal coordinates. These are precisely the Develin–Sullivant coordinates after eliminating redundant marginal entries: on edge $k,k+1$ the four probabilities are $q_k,\ p_k-q_k,\ p_{k+1}-q_k,\ 1-p_k-p_{k+1}+q_k$. The lattice is exactly the integer coordinate lattice, since the zero assignment, singleton assignments, and assignments with only two adjacent ones generate its affine lattice by subtracting their appropriate singleton vectors. All bit assignments are vertices because their $p$-projection is a cube vertex.

The nonnegative edge probabilities describe $P_n$: sample the first bit with the given mean, then sample each next bit conditionally using the corresponding edge law (an arbitrary conditional is allowed on a null event). For $n=1$, $P_1=[0,1]$; for $n\ge2$ full dimension follows from the independent fair-bit data. Every pulling triangulation is regular and unimodular: every facet slack is integral and equals zero or one at vertices, including facets of faces cut out by original inequalities. Thus each cone in the recursive pulling construction has lattice height one in its intrinsic lattice, preserving normalized volume one. This is the original unimodularity observation (Develin and Sullivant 2003, Theorems 5.1 and 5.5).

Fix a pulling triangulation $T_n$ starting at the all-one assignment. Orient each path towards its distinguished last endpoint. For staircase products use a separate fixed total vertex order, sorting first by the distinguished endpoint bit (zero before one).

# Split facets and exact local transport

At the all-one assignment, among the four edge slacks only $q_i$ is nonzero. Thus the opposite facets are exactly $F_i=\{q_i=0\}$ for $1\le i<n$. Each really has codimension one: for the split into paths of lengths $i,j=n-i$, $F_i$ is represented by $$\{(x,y)\in P_i\times P_j:p(x)+p(y)\le1\},$$ where $p$ denotes the cut-end vertex coordinate on each component. Use the canonical orientation in each child (the right component is reversed so both distinguished endpoints are at the cut). Projection forgetting $q_i=0$ is an affine lattice isomorphism: the displayed constraint precisely makes the dropped edge law feasible, and a product neighborhood of strictly interior points with both endpoint probabilities less than $1/2$ has full dimension $2n-2$. The pulling triangulation induces a unimodular triangulation $U_i$ on this facet, and every full simplex of $T_n$ is a cone from the all-one vertex over exactly one full simplex of one such $U_i$.

Let $R$ denote simultaneous bit complementation on a child, an affine unimodular involution with $p(Ry)=1-p(y)$, $q_k(Ry)=1-p_k(y)-p_{k+1}(y)+q_k(y)$. Use $x,Ry$ as physical product coordinates for $F_i$, and $x,y$ as canonical child coordinates. The cut is now $p(x)\le p(y)$. Triangulate $P_i\times P_j$ in canonical coordinates by the staircase triangulation of each product of a full simplex of $T_i$ and a full simplex of $T_j$, using the cut-bit-first vertex orders above. These triangulations agree on faces: their monotone lattice paths merge cumulative barycentric coordinates, with zero coordinates dropped on restriction. A staircase simplex is indexed by the two factor simplices and the word of left/right steps from the lower to upper corner. It is unimodular because consecutive edge differences interleave the two factor lattice bases. Each factor full simplex has both bits among its vertices because $p$ is a nonconstant affine coordinate on the full-dimensional factor polytope. Along its ordered list, $p$ changes from zero to one at one step. The two distinguished flip steps of a staircase word are different. If the right flip occurs first then $p(x)\le p(y)$ at all vertices of the staircase simplex, and strictly so at at least one; if the left flip occurs first the reverse holds. So the half-product has a face-compatible triangulation consisting exactly of right-flip-first staircase simplices. Call its image in physical $F_i$ by $(x,y)\mapsto (x,Ry)$ the triangulation $V_i$. No compatibility of $V_i$ across distinct facets or global regularity of their cones is claimed.

To attach $V_i$ to $U_i$, use the following *local geometric matching*, performed separately in each exact facet. Join a full simplex of $U_i$ to one of $V_i$ only when their intersection has positive intrinsic volume. Every simplex on either side has the same normalized intrinsic volume 1. For a set $\mathcal A$ of simplices of $U_i$, up to a set of volume zero their union is covered by the neighbors in $V_i$; hence these neighbors have cardinality at least $|\mathcal A|$. Hall’s theorem and identical total volume give a perfect matching. This is a constructive finite map: enumerate the rational simplices in fixed lexicographic vertex-list order, check positive interior overlap by rational linear inequalities, and use lexicographically first augmenting paths for the bipartite graph. Fix this matching for each $i,n$ once, and use it in both directions. The matching uses only geometric overlap, no tree ranks or counts. It makes the final bijection noncanonical.

# Direct recursive map and its inverse

Define the map for any totally ordered label set $S$ of size $2n-1$. For $n=1$ map the unique interval simplex to the single vertex bearing the only label. For $n>1$, a full simplex of $T_n$ determines the unique opposite facet $F_i$ of its cone and an induced facet simplex of $U_i$. Move by the fixed overlap matching into $V_i$, and read its factor simplices from $T_i,T_j$ and its staircase word. Set the root label to $\min S$. Read the other labels in increasing order and allocate them according to left/right letters of the staircase word. The child label sets have sizes $\dim P_i=2i-1,\ \dim P_j=2j-1$. Recursively build the two increasing full binary subtrees and attach them as unordered children. For Poupard’s convention, orient by larger descendant maximum.

For the inverse, read the root and its two subtrees. Give the subtrees tentative left/right orientation, put $i,j$ according to their respective sizes $(2i-1,2j-1)$, and recursively recover the canonical factor simplices. The sorted labels of the two subtrees uniquely determine the shuffle. Swapping the tentative orientation swaps the two factor simplices, their cut-first ordered vertex lists, and the left/right letters of the same word. In canonical coordinates this exchanges $p(x)\le p(y)$ with $p(y)\le p(x)$; by the two distinct flip steps, exactly one tentative orientation gives a simplex in the cut half. This holds even for $i=j$: the disjoint nonempty child label sets still distinguish the two candidates and their first flip steps. That chosen orientation uniquely specifies $F_i$ and a simplex in $V_i$, after the known right-complement map. Use the inverse local matching and cone to recover the original simplex. The inverses are by induction with no count of Poupard objects required.

# Related Work

Develin and Sullivant (Develin and Sullivant 2003) obtained the degree recurrence and identified Poupard’s generating function (Poupard 1989). The new contribution is the recursive geometric bijection, not the equal counts.

# AI Usage

An OpenAI research agent derived the facet splitting, local geometric matching, and recursive inverse.

# AI Reviewers

An independent OpenAI reviewer and Dot checked lattice volumes, staircase rule, matching and inverse.





Develin, Mike, and Seth Sullivant. 2003. “Markov Bases of Binary Graph Models.” *Annals of Combinatorics* 7: 441–66. <https://doi.org/10.1007/s00026-003-0196-9>.





Poupard, Christiane. 1989. “Deux Propriétés Des Arbres Binaires Ordonnés Stricts.” *European Journal of Combinatorics* 10: 369–74. <https://doi.org/10.1016/S0195-6698(89)80009-5>.




