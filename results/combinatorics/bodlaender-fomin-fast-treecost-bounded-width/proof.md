# Bounded Width of Fast-Cost Optimal Tree Decompositions (2002)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every finite graph of treewidth at most $k$ admits a minimum-cost tree decomposition of width at most $4k+6$ for any fast bag-cost function $f$, meaning $f(i+1)\ge 2f(i)$. We split the decomposition along a minimum separator and contract redundant separator-only bags. This gives a pointwise additive-cost comparison and a strict decrease whenever a positive-cost decomposition contains an oversized bag. The bound is uniform in $f$ and proves the conjecture of Bodlaender and Fomin formulated in their 2002 report and 2005 article.

## Original question

Hans L. Bodlaender and Fedor V. Fomin, [*Tree decompositions with small cost*](https://www.cs.au.dk/~gerth/alcom-ft/TR/ALCOMFT-TR-02-14.html), ALCOM-FT Technical Report 02-14 (May 2002), §7, p. 16, Conjecture 29 ([PostScript](https://www.cs.au.dk/~gerth/alcom-ft/TR/ALCOMFT-TR-02-14.ps.gz)), and the [journal version](https://fedorvf.github.io/articles/2005/2005b.pdf#page=9), *Discrete Applied Mathematics* 145 (2005), 143–154, [doi:10.1016/j.dam.2004.01.008](https://doi.org/10.1016/j.dam.2004.01.008), §7, p. 151, Conjecture 26, ask:

> Let $f$ be a fast function. There exists a function $g_f$, such that for all graphs $G$ of treewidth at most $k$, $tc_f(G)=tc_{f,g_f(k)}(G)$.

Here a function $f:\mathbb N\to\mathbb R^+$ is *fast* if $f(i+1)\ge 2f(i)$ for every $i$. The cost of a finite tree decomposition is the sum of $f$ evaluated at its bag cardinalities. The quantity $tc_f$ minimizes this cost over all decompositions; $tc_{f,w}$ restricts the width to at most $w$. The conjecture allows $w>k$. The authors establish the special case of treewidth at most two and exhibit a cograph for which optimal cost and optimal width cannot be attained together.

## Result

**Theorem.** For every finite nonempty graph $G$ of treewidth at most $k\ge0$ and every fast nonnegative bag-cost function $f$, a minimum-$f$-cost tree decomposition has width at most $4k+6$. Thus $g_f(k)=4k+6$ is valid uniformly in $f$. If $f$ is positive on positive sizes, every optimum has this bound.

## Proof

Write $K=k+1$. A tree decomposition means that every vertex is in a bag, every edge has both endpoints in some bag, and the set of nodes containing each fixed graph vertex is connected. The standard width is maximum bag size minus one. For a graph path $P$, the union of the subtrees belonging to its vertices is connected: consecutive subtrees intersect because the corresponding edge is covered. Consequently if the path meets bags at nodes $a,b$, it meets the bag at every node of the $a$–$b$ tree path.

Existence and tie-breaking: for any finite tree decomposition, if an adjacent bag is contained in the other, contracting their edge and assigning the larger bag preserves all decomposition axioms (for each vertex its connected node set is carried to the connected image). The cost does not increase. For a nonempty graph choose a nonempty root and contract until no adjacent containment remains. Each nonroot node then has at least one vertex not in its parent; such a vertex has this node as the unique node nearest the root of its occurrence subtree. Thus the chosen vertices for distinct nonroot nodes are distinct and none belong to the root. The resulting tree has at most $|V(G)|$ nodes. There are finitely many decompositions on at most this number of nodes up to node labels, so a cost minimum exists. If $f$ can vanish, among all minimum-cost decompositions with nonempty bags choose one whose vector of counts of bags of sizes $|V(G)|,|V(G)|-1,\dots,1$ is lexicographically minimum. This exists by well-ordering of the finitely many-coordinate nonnegative integer vectors, or by the containment contractions, which also never increase fatness. When $f$ is positive, no tie breaker is needed. Empty bags, if introduced in intermediate constructions, can be removed by parent contractions; no evaluation of $f(0)$ is needed.

Let $D=(T,(V_t))$ be such an optimal decomposition. Suppose $W=V_s$ has size $m\ge4K+4$. Independently choose a decomposition of $G$ of width at most $k$; assign each vertex of $W$ a home node of this latter decomposition containing it, and give nodes the number of assigned vertices as weights. A finite tree with total nonnegative weight $m$ has a centroid node with every component of its deletion of weight at most $m/2$: move toward a component of weight greater than $m/2$ while such a component exists; the move cannot reverse and the process terminates. Let $S$ be the bag at this centroid, with $|S|\le K$. A vertex outside $S$ has its occurrence subtree wholly in one branch of the centroid. Adjacent vertices outside $S$ must belong to the same branch by their common bag. Hence each component of $G-S$ contains at most $m/2$ vertices of $W$.

Partition the components of $G-S$ into two groups, both containing at least $K+2$ vertices of $W$. Indeed at least $m-K$ vertices of $W$ lie outside $S$. If a component contains at least $K+2$ of them, select that component as the first group; its weight is at most $m/2$ and the remaining weight is at least $m/2-K\ge K+2$. Otherwise keep adding components until the weight first reaches at least $K+2$. The weight just before that step is at most $K+1$, and the added weight at most $K+1$, so the selected weight is at most $2K+2$. Remaining weight is at least $m-K-(2K+2)\ge K+2$. Select sets $Z_1,Z_2\subset W\setminus S$ of precisely $K+2$ vertices respectively in the two groups. They are disjoint, and separated by $S$.

A $Z_1$–$Z_2$ vertex separator is allowed to contain terminal vertices. Let $X$ be one of minimum cardinality $\ell$, so $\ell\le K$. Among those of minimum cardinality, minimize
$$ \sum_{x\in X}d(x),\qquad d(x)=\min\{\mathrm{dist}_T(s,u):x\in V_u\}.$$
This minimum exists because the graph is finite. We emphasize that $T$ now denotes the original cost-optimal decomposition, not the width-$k$ auxiliary decomposition. Let $C_1$ be the union of the vertex sets of the components of $G-X$ that meet $Z_1$, and put $C_2=V(G)\setminus(X\cup C_1)$. Then $Z_i\setminus X\subset C_i$, and no edge joins $C_1$ to $C_2$.

By the vertex form of Menger's theorem for two disjoint sets (allowing separators meeting the terminal sets), there are $\ell$ mutually vertex-disjoint $Z_1$–$Z_2$ paths. Every such path meets $X$, and since $|X|=\ell$, each meets exactly one vertex of $X$, and every vertex of $X$ occurs on one path. For each $x\in X$, the two subpaths from $x$ to their respective terminal sets lie in $C_i\cup\{x\}$, with the possible trivial subpath when its terminal is $x$. Distinct such subpaths on the same side are vertex-disjoint.

Root $T$ at $s$. For each $x\in X$ let $t_x$ be a nearest node containing $x$ to $s$. It is unique because the occurrence set is a subtree. On two disjoint copies of $T$, define the bags, for $i=1,2$ and $t\in T$, by
$$
B^i_t=(V_t\cap(C_i\cup X))\cup
\{x\in X:t\in[t_x,s]_T\}.
$$
Each copy is a tree decomposition of $G[C_i\cup X]$: original vertices and edges on that side remain covered, occurrences of vertices in $C_i$ remain unchanged, and the occurrence subtree for each $x\in X$ has been augmented by a path joining it to the root. Both root bags contain $X$. Connect the copies by the edge joining their roots, obtaining a tree decomposition of $G$ with possibly empty temporary bags. Edge coverage is valid since no edge joins $C_1,C_2$. For vertices in $X$ the two augmented subtrees are connected across the new root edge.

**First estimate:** For each $i,t$, $|B_t^i|\le |V_t|$. To see this, write $j=3-i$. For a newly added vertex $x\in B_t^i\setminus V_t$, the node $t$ lies on $[t_x,s]_T$. The subpath from $x$ to its terminal in $Z_j$ meets $V_{t_x}$ and $V_s$; hence meets $V_t$. The meeting vertex cannot be $x$, since $x\notin V_t$, so is in $C_j\cap V_t$. The chosen subpaths for different newly added vertices are disjoint and therefore give distinct meeting vertices. These vertices were removed when restricting $V_t$ to $C_i\cup X$. Thus $|B_t^i\setminus V_t|\le |V_t\cap C_j|$, as claimed.

**Equality estimate:** If $|B_t^i|=|V_t|$, then $B_t^j\subseteq X$. It suffices to prove $V_t\cap C_j=\varnothing$, because the new additions all belong to $X$. By symmetry suppose $i=1$. Suppose $V_t\cap C_2\ne\varnothing$ and set $Y=B_t^1\setminus V_t$. Equality in the first estimate gives $|Y|=|V_t\cap C_2|>0$. Replace the separator by
$$ X'=(X\setminus Y)\cup(V_t\cap C_2). $$
It has cardinality $\ell$ and separates $Z_1,Z_2$. For suppose a path avoiding $X'$ joins them. It must meet $X$, and its last vertex in $X$, say $y$, belongs to $Y$. Every $y\in Y$ lies outside $V_s$: a vertex of $X\cap V_s$ has $t_y=s$ and cannot be newly added anywhere. Consequently the endpoint in $Z_2$ is not in $Y$; since the path avoids $X\setminus Y$, that endpoint is outside $X$. The part of the path after its last $X$-vertex $y$ therefore lies in the single component of $G-X$ containing its endpoint, which is within $C_2$. The path from $y$ to that endpoint must meet $V_t$ by the path property, because $y\in V_{t_y}$, the endpoint is in $V_s$, and $t\in[t_y,s]_T$. As $y\notin V_t$, its meeting is after $y$ and belongs to $V_t\cap C_2\subset X'$, a contradiction.

For every $y\in Y$, $t$ lies on $[t_y,s]_T$ and is different from $t_y$, because $y\notin V_t$. Hence $d(y)=\mathrm{dist}_T(t_y,s)>\mathrm{dist}_T(t,s)$. For every $z\in V_t\cap C_2$, $d(z)\le\mathrm{dist}_T(t,s)$. Since equally many vertices were replaced, the sum of distances for $X'$ is strictly smaller than for $X$, contradicting the minimizing choice. This proves the equality estimate. It is the same-root case of Bellenbaum–Diestel's equality property (1); the proof is included to avoid requiring any unspoken leanness or optimal-width condition on $D$.

**Root estimate:** Both $B_s^i$ have size at most $m-2$. In fact, $B_s^i=(W\cap C_i)\cup X$. At least $|Z_j|-|X\cap Z_j|\ge K+2-|X\cap W|$ vertices are removed from $W$ on the opposite side. Exactly $|X\setminus W|$ vertices are added, so
$$ m-|B_s^i|\ge K+2-|X\cap W|-|X\setminus W|=K+2-|X|\ge2.$$
Both root bags are nonempty, since they contain $Z_i\setminus X$, which has at least two vertices.

**Contractions and additive cost.** For every original node $t$ where one of its two new bags has size equal to $|V_t|$, mark the opposite new bag for deletion. If both copies have equality, mark one of them for deletion and retain the other. The equality estimate guarantees each marked bag is a subset of $X$. Neither root is marked, by the root estimate. Every marked bag is contained in each ancestor bag of its copy, because both the marked bag and the root contain every vertex of that marked bag and the occurrence sets are subtrees. Contract each marked vertex of the copy tree into its parent; one can perform the contractions from deepest marked nodes upward. The parent keeps its exact existing label, as the child label is contained in it. Reconnecting the contracted node's children to the parent is legitimate by the adjacent-containment contraction property proved above. This remains true when the parent is itself marked, and the nonmarked bags are unchanged in cardinality. Remove any remaining empty bags by the same contraction; roots are nonempty. We obtain a valid decomposition, with each original node contributing at most the following cost:

* If a copy had the original size, at most one copy survives, hence contributes at most $f(|V_t|)$.
* If neither had that size, at most two strictly smaller nonempty bags survive, hence their total cost is at most $2f(|V_t|-1)\le f(|V_t|)$ when $|V_t|\ge2$. For $|V_t|=1$ no smaller nonempty bag can survive, so total is zero.
* At $t=s$ the two surviving root bags have size at most $m-2$, contributing at most $2f(m-2)\le f(m)/2$.

If $f(m)>0$, summing over the original nodes gives a strict decrease in total cost, contrary to optimality. This covers the strictly positive convention in the original source. Even for a nonnegative $f$ that can vanish, if total cost does not strictly decrease, the new decomposition has smaller lexicographic fatness. Indeed each original node contributes at most one bag of its original size, and if it contributes such a bag it contributes no other bag. Pick the largest size $h$ of an original bag for which no bag of that same size survives from its copies; such a bag exists at $s$. Larger bags each contribute exactly one unchanged size and no other copies, so counts at sizes larger than $h$ are unchanged and counts at $h$ strictly decrease. This contradicts the tie-breaking choice. Thus there is no bag of size at least $4K+4$. The largest bag has size at most $4K+3$, giving width at most $4K+2=4k+6$, as required.

## Consequences and limitations

Theorem 27 of Bodlaender and Fomin computes $tc_{f,w}(G)$ in $O(n^{w+2})$ time plus evaluations of $f(1),\ldots,f(w+1)$ under their arithmetic conventions. With $w=4k+6$ this yields polynomial-time computation for fixed $k$ and polynomial-time computable fast $f$. No optimal linear constant, fixed-parameter running time, or heterogeneous bag-cost result is asserted. The null graph, when included, is handled by the trivial decomposition under the corresponding convention.

## Related work

The separator split and its equality estimate are due to Patrick Bellenbaum and Reinhard Diestel, [*Two short proofs concerning tree-decompositions*](https://www.math.uni-hamburg.de/home/diestel/papers/LeanTDs.pdf#page=3), *Combinatorics, Probability and Computing* 11 (2002), 541–547, Theorem 3 and equations (1)–(2). Their modification compares lexicographic fatness. The additional step here contracts the opposite copied bag when one copy has the original size, so the resulting comparison controls the sum of bag costs, not just fatness. The adjacent-containment contraction is already Bodlaender–Fomin's Lemma 3; their minimal-triangulation argument also makes use of the growth condition to pay for split cliques.

Hendrey and Wood, [*Optimal tree-decompositions with bags of bounded treewidth*](https://doi.org/10.1017/S0963548326100522), arXiv:2511.22196 (2025), CPC 35 (2026), 747–766, Lemma 12, use a related same-root duplication and fatness comparison to prove irreducibility of bags of an atomic decomposition. Hendrey, Hickingbotham, Hodor and Wood [arXiv:2607.27601v1](https://arxiv.org/abs/2607.27601v1), Lemma 28, reprise that statement. Their results concern the subgraphs induced by bags of a width-optimal decomposition, not unrestricted additive cost.

Bodlaender and Nederlof, [*Subexponential time algorithms for finding small tree and path decompositions*](https://arxiv.org/pdf/1601.02415v2#page=22), §5, consider the cost problem subject to a prescribed width restriction. Korhonen's [2020 MSc thesis](https://tuukkakorhonen.com/papers/msc-thesis.pdf#page=20), §2.5, Definition 5 and Proposition 6, treats fast clique-sum objectives and minimal triangulations, including total table size in §3.4. Dereniowski and Stański [*On tradeoffs between width- and fill-like graph parameters*](https://doi.org/10.1007/s00224-018-9882-1), §§5 and 7, treat simultaneous treewidth and fill-in objectives. Könen, Röglin and Stuck [*Parameterized algorithms for computing Pareto sets*](https://arxiv.org/abs/2509.06124v1), ESA 2025, and Kangas, Koivisto and Salonen [*A faster tree-decomposition based algorithm for counting linear extensions*](https://doi.org/10.1007/s00453-019-00633-1), study other optimization and algorithmic objectives. These distinct results do not give the present uniform bound for an unrestricted optimum.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the original question and the related literature within the stated scope. No formalization or human review is claimed.
