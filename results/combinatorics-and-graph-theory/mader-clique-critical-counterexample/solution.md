# A Finite Clique-Critical Graph for Vertex Connectivity

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Mader asked whether a finite graph can have every complete subgraph contained in a minimum vertex cut. We construct one with $29\,470$ vertices and connectivity $29\,400$. In its complement we exhibit disjoint bicliques of maximum order with no independent transversal. The obstruction comes from two cycles of length $190$ attached to each vertex of a central biclique. Adding universal vertices gives examples at every higher connectivity.

## 1. The question

All graphs are finite, simple and undirected. A noncomplete graph $G$ is *clique-critical* for vertex connectivity if every complete subgraph has its vertex set in a minimum vertex cut of $G$. Mader called such graphs $\mathcal C$-critical and asked whether any exist [1]. Kriesell records the conjecture that there are none [2, Conjecture 5.4].

**Theorem 1.** For every $k\ge29\,400$ there is a noncomplete graph $G$ on $k+70$ vertices of connectivity $k$ such that $\kappa(G-S)=k-|S|$ for every clique $S$ in $G$.

Here a clique means any set of pairwise adjacent vertices. It suffices to test maximal ones for containment in a minimum cut, since this property passes to subsets. The theorem concerns cliques, not arbitrary sets of a prescribed size.

A *biclique* of $H$ consists of two nonempty disjoint sets $L,R$ with all edges between them present. Edges within either set are unrestricted. Write $\sigma(H)$ for the maximum order $|L|+|R|$ of a biclique. When $H$ has an edge and $G$ is its complement,

$$
 \kappa(G)=|V(H)|-\sigma(H).
$$

Indeed, the complement of $L\cup R$ is a vertex cut of $G$, and the vertices left after removing a cut can be partitioned into two nonempty unions of components. These form a biclique of $H$.

It therefore suffices to find a graph $H$ with a family of pairwise disjoint bicliques of order $\sigma(H)$ with no independent transversal: every independent set must miss at least one entire biclique. For any independent set $S$ the complement of the missed biclique is a minimum cut containing $S$. We have $\sigma(H-S)=\sigma(H)$, giving the claimed equality for $G-S$. Our construction uses the idea of attaching a private obstruction to each possible first choice, familiar from constructions without independent transversals [3, Appendix A]. We also have to exclude larger bicliques formed by the added edges.

## 2. The construction

Start $H$ with a central $K_{35,35}$. For each of its $70$ vertices $v$, add a private group of six blocks. Distinct groups have no edges between them. Within the group at $v$ use indices $1,\ldots,6$, and add the following edges only.

1. In block $i$ join every vertex of a set $A_i$ of size $64$ to every vertex of a set $B_i$ of size $6$. Write $B_i=X_i\cup\{y_i\}$, where $|X_i|=5$. Join $v$ to all vertices of $X_i$ in every block. Make $y_1,\ldots,y_6$ pairwise adjacent.
2. Split the blocks into the two triples $(1,2,3)$ and $(4,5,6)$. In each triple, use all $64$ vertices of the first $A_i$ and $63$ vertices of each of the next two as *cycle vertices*. Join the one unused vertex $d_i$ of each of the latter two sets to $v$. Thus four vertices $d_i$ occur in the group.
3. In each triple separately, place the $190$ cycle vertices in cyclic order in three consecutive intervals of sizes $64,63,63$, one per block in the listed order. Join two of these vertices precisely when their distance in this cyclic order is at least $64$. The cycle specifies the order only: its consecutive pairs are not edges of $H$.

All blocks are vertex-disjoint and disjoint from the central biclique. Their orders give $|V(H)|=70+70\cdot6\cdot70=29\,470$. Each central vertex has degree $35+6\cdot5+4=69$. A cycle vertex has $190-1-2\cdot63=63$ neighbors on its cycle and six in its block. Vertices in $X_i$, vertices $y_i$ and vertices $d_i$ have degrees $65,69,7$, respectively. Thus the maximum degree is $69$.

**Lemma 2.** Every independent set of $H$ misses the central biclique or one of the private blocks.

*Proof.* Suppose the set contains a central vertex $v$. In the group at $v$ it avoids all $X_i$ and all $d_i$. It contains at most one $y_i$, so one of the two triples has no selected $y_i$. To meet all three blocks of that triple, the set would have to contain cycle vertices from all three intervals.

On the cycle, all selected vertices have pairwise distance at most $63$. They lie in an arc of at most $64$ consecutive vertices. Indeed, relative to any one selected vertex at $0$, the others have representatives in $[-63,63]$. The difference of the two extremes is at most $126$, so the other way around has length at least $64$. The difference must therefore be at most $63$. But an arc meeting all three intervals contains a full intervening interval of length at least $63$ and at least one vertex on each side, requiring at least $65$ vertices. ∎

**Lemma 3.** A biclique consisting entirely of cycle vertices has order at most $64$.

*Proof.* It lies on one cycle since there are no edges between cycles. Color its vertices by their two sides. In cyclic order there are at least two changes of color. At each such change at least $63$ unselected vertices intervene, by the edge rule. The two gaps are disjoint, leaving at most $190-2\cdot63=64$ selected vertices. ∎

## 3. The maximum biclique order

**Lemma 4.** We have $\sigma(H)=70$.

*Proof.* The central biclique gives the lower bound. Let $L,R$ be the sides of any biclique. If either side is a singleton the maximum degree gives the upper bound, so assume both have size at least two. Write $N$ for open neighborhoods in $H$.

Suppose first that $x\in X_i$ belongs to $L$, exchanging the sides if needed. We have $R\subseteq A_i\cup\{v\}$, where $v$ owns this group. If $v\in R$, choose $a\in R\cap A_i$. Then $L\subseteq N(v)\cap N(a)=X_i$, giving order at most $5+65$. If $v\notin R$ and $R$ contains $d_i$, it also contains a cycle vertex of $A_i$; their common neighborhood is $B_i$, giving order at most $6+64$. Otherwise $R$ consists of cycle vertices of $A_i$. All vertices of $L$ outside $B_i$ are cycle vertices as well. Lemma 3 bounds their number plus $|R|$ by $64$ if there are any, and $|R|\le64$ otherwise.

We may now assume no $X_i$ is represented. If $d_i\in L$, then $R=\{v,y_i\}$ and $N(v)\cap N(y_i)=\{d_i\}$, impossible. This also excludes $d_i$ on the other side. Consequently, if a central vertex occurs, the whole biclique is central: the only remaining neighbors of central vertices are central.

Only cycle vertices and the vertices $y_i$ remain. If a side consists solely of vertices $y_i$, so does the other, since a cycle vertex has just one such neighbor and each side has size at least two. The order is then at most six. Otherwise both sides contain cycle vertices, so each has at most one vertex $y_i$. Lemma 3 bounds the total by $64+2$. ∎

Lemmas 2 and 4 prove Theorem 1 at $k=29\,400$ by the complement formula. Adding isolated vertices to $H$ preserves both lemmas and proves it for all larger $k$.

## 4. Independent check

The accompanying [Python program](verify.py) checks the construction directly. A biclique containing a central edge $vw$ and a private vertex has a singleton side. Indeed that vertex is adjacent to one endpoint, say $v$, and its only common neighbor with $w$ is $v$. A biclique without a central edge lies in a single group with its center, since it is connected and removing the central edges separates the groups.

After checking degrees we enumerate all intersections of open neighborhoods in the central graph and in one group with its center. Any biclique can be enlarged on one side to such an intersection, and then enlarged on the other to the common neighborhood of the first. This gives maximum order $70$ in both graphs. Backtracking over the six blocks finds no independent transversal compatible with their center.

## AI Usage

OpenAI Dot developed the construction, proof and verification code and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] W. Mader, [Generalizations of critical connectivity of graphs](https://doi.org/10.1016/0012-365X(88)90216-6), *Discrete Mathematics* 72 (1988), 267–283. See Example I(4), p. 269, and Section 3, p. 276.

[2] M. Kriesell, [Minimal connectivity](https://arxiv.org/pdf/1101.2357#page=13), arXiv:1101.2357 (2011), Conjecture 5.4, p. 13.

[3] P. Haxell and R. Wdowinski, [Degree criteria and stability for independent transversals](https://doi.org/10.1002/jgt.23085), *Journal of Graph Theory* 106 (2024), 352–371.
