# Paired domination in generalized prisms: edge-criticality and universal fixers (2011)

We answer two questions posed by Mynhardt and Schurch in 2011. A nine-vertex tree is not paired-domination edge-critical, yet its paired domination number drops from six to four in a generalized prism. We also give noncomplete universal paired fixers, including a connected family and disconnected examples of arbitrarily large paired domination number. Among graphs on at least three vertices with paired domination number two, universal paired fixers are exactly those with more than half of their vertices universal.

## Questions
Mynhardt and Schurch [@mynhardt2011, Section 6, Problems 1(iv) and 3(ii), pp. 21–22] ask whether a strict reduction in paired domination number under some generalized prism implies edge-criticality. They also ask for examples of noncomplete universal paired fixers, as a fallback to the general classification question. We answer the first question negatively and give examples for the second.

All graphs considered below are finite and simple, with no isolated vertices. A *paired dominating set* of a graph $G$ is a set $S\subseteq V(G)$ which dominates every vertex outside $S$ and whose induced subgraph $G[S]$ has a perfect matching. Its minimum cardinality is the paired domination number $\gamma_{\rm pr}(G)$. The number is even. A *support vertex* is a vertex adjacent to a leaf, that is, a vertex of degree one.

For a permutation $\pi$ of $V(G)$, form the generalized prism $\pi G$ from two disjoint copies $G_1,G_2$ of $G$ by adding the edges $v_1\pi(v)_2$ for all $v\in V(G)$, where $v_i$ denotes the copy of $v$ in $G_i$. A graph is paired-domination edge-critical if $\gamma_{\rm pr}(G+e)<\gamma_{\rm pr}(G)$ for every absent edge $e$; a universal paired fixer satisfies $\gamma_{\rm pr}(\pi G)=\gamma_{\rm pr}(G)$ for every permutation $\pi$.

## A connected counterexample to edge-criticality
Take the nine-vertex tree $G$ with vertex set $\{x,y,p,q,a,b,c,u,v\}$ and edge set
$$
  \{xy,xp,xq,xa,xb,yc,pu,qv\}.
$$
Thus $x,y,p,q$ induce a star, with center $x$. Two leaves $a,b$ are attached to $x$ and one leaf to each of $y,p,q$.

Every support vertex lies in every paired dominating set. Indeed, if an adjacent leaf is not selected then its sole neighbor must dominate it, and if the leaf is selected its sole neighbor is its only possible matching partner. Therefore every paired dominating set includes $x,y,p,q$. The subgraph induced by these four vertices is a star and has no perfect matching. Since the cardinality must be even, $\gamma_{\rm pr}(G)\geq6$. The set $\{x,y,p,q,u,v\}$ attains equality, with matching $xy,pu,qv$.

Let $\pi=(x\ u)(y\ v)$, fixing all other vertices, and select
$$
  W=\{x_1,y_1,x_2,y_2\}.
$$
The edges $x_1y_1,x_2y_2$ form a perfect matching in $W$. In each copy the selected pair dominates all vertices except the copies of $u,v$. These four missing vertices are dominated across the prism matching, because $\pi$ interchanges $x,u$ and $y,v$. Hence $\gamma_{\rm pr}(\pi G)\leq4<6=\gamma_{\rm pr}(G)$.

Now add the absent edge $ay$. The vertices $x,y,p,q$ remain support vertices, retaining the leaves $b,c,u,v$, respectively. They still induce the same star, so every paired dominating set in $G+ay$ has at least six vertices. The old size-six set is still a paired dominating set. Consequently
$$
  \gamma_{\rm pr}(G+ay)=\gamma_{\rm pr}(G)=6.
$$
Thus $G$ is not paired-domination edge-critical, answering Problem~1(iv).

## Connected noncomplete universal paired fixers
A universal vertex means one adjacent to every other vertex of its graph; it is not the same notion as a universal paired fixer.

**Theorem.**
Let $G$ have $n\geq3$ vertices, and let $U$ be its set of universal vertices. For every permutation $\pi$,
$$
  \gamma_{\rm pr}(\pi G)=2\quad\Longleftrightarrow\quad
  U\cap\pi^{-1}(U)\neq\varnothing.
$$
In particular, among graphs with $\gamma_{\rm pr}(G)=2$, the universal paired fixers are precisely the graphs with $|U|>n/2$.


**Proof.**
A paired dominating set of cardinality two cannot be wholly in one copy: it could dominate at most two vertices of the other copy, which has $n\geq3$ vertices. It must therefore consist of a cross edge $u_1\pi(u)_2$, since the two selected vertices must be matched. The only vertex in $G_1$ adjacent across the matching to the selected vertex $\pi(u)_2$ is the already selected $u_1$. Thus each other vertex of $G_1$ must be adjacent within $G_1$ to $u_1$. Similarly, every other vertex of $G_2$ is adjacent to $\pi(u)_2$. Both $u$ and $\pi(u)$ are universal in $G$. Conversely, if they are universal, their cross edge is itself a paired dominating set.

The intersection condition holds for all $\pi$ when $2|U|>n$, since two subsets of $V(G)$ of size $|U|$ must intersect. When $2|U|\leq n$, there is an injection from $U$ to $V(G)\setminus U$; extend it to a permutation of all $V(G)$. The condition fails for this permutation. This proves the characterization under $\gamma_{\rm pr}(G)=2$.


In particular the prism used in the previous section cannot have paired domination number two, because the tree has no universal vertex. Its number is exactly four.

If $G$ has more than $n/2$ universal vertices then it has $\gamma_{\rm pr}(G)=2$: two of them form a paired dominating set. The noncomplete connected graph $K_n-e$, obtained from a complete graph by deleting a single edge, has $n-2$ universal vertices. Hence $K_n-e$ is a universal paired fixer whenever $n\geq5$. This answers the fallback Problem~3(ii), asking for noncomplete examples.

## Examples of arbitrarily large paired domination number
For completeness, noncomplete universal paired fixers can have arbitrarily large paired domination number. Take $t\geq2$, $s\geq2t$, and let $G$ be the disjoint union of $t$ copies of $K_s$. Each of its components requires at least two selected vertices in a paired dominating set and two adjacent vertices suffice. Thus $\gamma_{\rm pr}(G)=2t$.

For an arbitrary permutation $\pi$, regard its prism matching as a bipartite multigraph on the clique indices of the first and second copies. Each side has $t$ vertices and each vertex has degree $s$. If $A$ is a set of indices on the first side, its $s|A|$ edges enter at most $s$ per index of its neighborhood, so $|N(A)|\geq |A|$. Hall's theorem provides a perfect matching of clique indices. For every matched pair, select the endpoints of the corresponding prism matching edge. The resulting set consists of $2t$ vertices, one in each clique in each copy. Its chosen cross edges form a perfect matching, and it dominates every clique.

On the other hand, if a paired dominating set in $\pi G$ had fewer than $2t$ vertices, some clique in some copy would contain no selected vertex. All $s$ vertices of this clique would then have to be dominated by their distinct matching partners in the other copy, requiring at least $s\geq2t$ selected vertices. This is impossible. Hence $\gamma_{\rm pr}(\pi G)=2t$ for every $\pi$.

## Related Work
The original paper already exhibits a strict reduction in paired domination for a particular edge-critical graph. The forced support-vertex property is also used there. Edwards, Gibson, Henning and Mynhardt's characterization of paired-domination edge-critical trees [@edwards2008] independently confirms noncriticality of our support-star tree, while our construction gives the explicit permutation and an absent edge preserving the number. We do not claim a new classification of critical trees.

The universal paired fixers above answer the explicit existential fallback in Problem~3(ii). The general characterization in Problem~3(i) and Problems~1(i)--(iii) are not addressed. The ordinary domination universal-fixer conjecture, Problem~2 in the source, was settled by Wash [@wash2014]; it is a different parameter.

## AI Usage
An OpenAI research agent found the support-star counterexample, the universal-vertex criterion and the equal-clique construction, and checked the historical questions and relevant literature.

## AI Reviewers
An independent OpenAI Dot agent checked both original question clauses, the domination and matching arguments, the examples and the relevant prior work. No Lean formalization is claimed.
