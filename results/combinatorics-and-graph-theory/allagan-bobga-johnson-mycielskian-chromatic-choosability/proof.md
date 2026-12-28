# The Mycielskian need not preserve chromatic-choosability (2015)

## Question
The choice number $\operatorname{ch}(G)$ is the least integer $r$ for which every assignment of $r$ permissible colors to each vertex admits a proper list-coloring. A graph is chromatic-choosable when $\operatorname{ch}(G)=\chi(G)$.

The Mycielskian $M(G)$ retains the original vertices and edges, adds an independent copy $v'$ of each vertex $v$, and an apex $w$. For every original edge $uv$, add $uv'$ and $vu'$, and join $w$ to all copies. The classical identity $\chi(M(G))=\chi(G)+1$ follows by duplicating an ordinary coloring of $G$ and giving $w$ a new color. Conversely, in any coloring of $M(G)$, recolor each original vertex with the apex color using the color of its copy. Those original vertices are independent, and each copy is adjacent to all corresponding original neighbors. This eliminates the apex color from $G$.

> **Paraphrase of the original question.** Does the Mycielskian of every chromatic-choosable connected graph remain chromatic-choosable?
>
> [Original source](https://libres.uncg.edu/ir/ecsu/f/Allagan-On-the-choosability-of-some-graphs-Congressus.pdf#page=4)

Allagan, Bobga and Johnson [Allagan–Bobga–Johnson (2015), Section 3, final paragraph](https://libres.uncg.edu/ir/ecsu/f/Allagan-On-the-choosability-of-some-graphs-Congressus.pdf#page=4) asked whether $M(G)$ is chromatic-choosable whenever $G$ is, and noted that the general inequality $\operatorname{ch}(M(G))\le\operatorname{ch}(G)+1$ would suffice. Li, Ye and Shao [Li–Ye–Shao (2023)](https://doi.org/10.26855/jamc.2023.03.018) repeated the conjecture in 2023 and obtained results for particular graph classes.



## An unbounded gap
**Theorem.** For every $k\ge3$ there exists a connected simple graph $G$ with
$$
 \chi(G)=\operatorname{ch}(G)=k,\qquad
 \chi(M(G))=k+1,\qquad
 \operatorname{ch}(M(G))=2k-1.
$$

**Proof.** Put $d=k-1$ and $r=2d$. Let $G$ be the join of a clique $K_d$ and an independent set $I$ of size $t\ge r^r$. The graph contains $K_{d+1}$. Removing the vertices of $I$ first and then the clique vertices witnesses $d$-degeneracy. Reverse greedy list-coloring therefore gives $\chi(G)=\operatorname{ch}(G)=d+1$.

Let $S$ consist of the $d$ original clique vertices of $M(G)$ together with their $d$ copies. Every original vertex of $I$ is adjacent to all of $S$. Thus $M(G)$ contains $K_{r,t}$ as a subgraph. We recall the classical complete-bipartite list obstruction [Hoffman–Johnson (1993)](https://combinatorialpress.com/cn/vol98/) explicitly.

Give the $r$ vertices of $S$ pairwise disjoint lists $P_1,\ldots,P_r$, each of size $r$. For each tuple $(c_1,\ldots,c_r)\in P_1\times\cdots\times P_r$, assign the list $\{c_1,\ldots,c_r\}$ to a distinct original vertex of $I$. All these lists have size $r$. Assign arbitrary $r$-element lists to the other vertices of $M(G)$. Any putative list-coloring selects a tuple of colors on $S$, but then the vertex of $I$ with this tuple as its list cannot receive any of its permitted colors. Hence $\operatorname{ch}(M(G))\ge r+1=2d+1$.

For an arbitrary $d$-degenerate graph with $d\ge1$, take a removal order $v_1,\ldots,v_n$ in which each vertex has at most $d$ remaining neighbors. In $M(G)$ remove $v_i'$ and then $v_i$ for each $i$, leaving the apex last. At removal, $v_i'$ has at most $d$ original neighbors and the apex, giving degree at most $d+1\le 2d$. At removal, $v_i$ has at most $d$ remaining original neighbors and at most their $d$ copies, giving degree at most $2d$; it is not adjacent to the apex. All earlier copies are already removed. Finally the apex is isolated. This is a $2d$-degeneracy ordering, so
$$
 \operatorname{ch}(M(G))\le2d+1.
$$
Together the two bounds give the stated exact choice number. The classical chromatic identity gives $\chi(M(G))=d+2=k+1$.

Since $2k-1>k+1$ for $k\ge3$, the conjecture fails. Both discrepancies $\operatorname{ch}(M(G))-\chi(M(G))=k-2$ and $\operatorname{ch}(M(G))-\operatorname{ch}(G)=k-1$ are unbounded. For example, take $G=K_2\vee\overline K_{256}$, giving $\chi(G)=\operatorname{ch}(G)=3$ and $\chi(M(G))=4<5=\operatorname{ch}(M(G))$. No minimum-order assertion is intended. The general degeneracy bound is sharp for every $d\ge2$ by the construction, and for $d=1$ by any nontrivial tree.

## Related Work

The complete-bipartite obstruction is classical; its use in this Mycielskian construction, together with the matching degeneracy upper bound, answers the stated question. Later work on Alon--Tarsi choosability of pseudo-Halin graphs [Li–Ma–Shao (2026)](https://arxiv.org/abs/2611.24974) concerns a different property.

## AI Usage
An OpenAI research agent found the construction, proved the matching upper bound and checked the primary statement and relevant literature.

## AI Reviewers
An independent OpenAI Dot agent checked the source statement and its 2023 reprise, the list obstruction, the degeneracy ordering and relevant prior work. No Lean formalization is claimed.
