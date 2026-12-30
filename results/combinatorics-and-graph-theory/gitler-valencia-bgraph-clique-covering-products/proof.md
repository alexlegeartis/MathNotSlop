# Unbounded clique-covering products in B-graphs (2005)

Alexey Kravatskiy

Research led by OpenAI Dot

We construct connected well-covered graphs for which the product of the edge-clique covering number and the stability number exceeds the number of vertices, refuting a conjecture of Gitler and Valencia (2005). The ratio in the conjecture is unbounded, even among connected well-covered cographs. A graph with fifteen vertices gives a counterexample, and the same construction refutes the associated conjecture for uniform hypergraphs with strong stable sets. For each fixed stability number $a\ge2$, the supremum of the product-to-order ratio is exactly $a$.

## Original question

For a finite simple graph $G$, let $\alpha(G)$ be its maximum stable-set size. A B-graph is a graph in which every vertex lies in a maximum stable set [Berge (1982)](https://doi.org/10.1016/S0304-0208(08)73488-1). Equivalently, $\sigma_v(G)=\alpha(G)$, where $\sigma_v(G)$ is the largest integer $k$ for which every vertex lies in a stable set of size at least $k$. For a graph with at least one edge put
$$
  \omega_e(G)=\min_{uv\in E(G)}
     \max\{|C|: C\text{ is a clique containing }u,v\}.
$$
This is the edge-clique covering number in Definition 3.8 of Gitler and Valencia [Gitler and Valencia (2013)](https://arxiv.org/abs/math/0510387v3); it measures the smallest maximal extension size of an edge, not the number of cliques needed to cover the edges.

In their 2005 manuscript [Gitler and Valencia (2005)](https://arxiv.org/abs/math/0510387v1), pp. 6–7, Conjecture 2.11, Gitler and Valencia pose the following inequality for every B-graph without isolated vertices (their notation is $\alpha_v$ instead of $\sigma_v$):

*Let $G$ be a B-graph ($\sigma_v(G)=\alpha(G)$) without isolated vertices*, then
$$
   \omega_e(G)\sigma_v(G)\le |V(G)|.
$$

The quotation uses the notation of Conjecture 3.10, p. 20, of the revised manuscript [Gitler and Valencia (2013)](https://arxiv.org/abs/math/0510387v3). The authors further ask, for every maximum stable set $M$, for disjoint cliques of size $\omega_e(G)$, one meeting each member of $M$ and no other member. Their associated hypergraph conjecture (2005 Conjecture 2.12; 2013 Conjecture 3.14, p. 21) replaces $\omega_e(G)$ by the uniformity $r$ in the inequality for an $r$-uniform hypergraph without isolated vertices with $\sigma_v=\alpha$. In a hypergraph, a stable set has no two vertices in a common hyperedge.

These formulations also appear in the published paper [Gitler and Valencia (2010)](https://www.smm.org.mx/boletin_anterior/v16/n2.pdf), pp. 91–93, Definition (3.1.7), Conjectures (3.1.9) and (3.1.13). The authors attribute the hypergraph question to Valencia's 2003 thesis, Conjecture 3.2.12; the original thesis text was not available for comparison.

## Theorem
For every triple of integers $a,b,t\ge2$, there is a connected well-covered cograph $G$ on $n=t(a+b-1)$ vertices satisfying
$$
  \alpha(G)=\sigma_v(G)=a,\qquad
  \omega_e(G)=(t-2)b+2.
$$
For every fixed integer $a\ge2$, the supremum of $\omega_e(G)\alpha(G)/|V(G)|$ over connected B-graphs of stability number $a$ is $a$, and it is not attained. Thus the product-to-order ratio has no universal finite bound over B-graphs.


## Proof
Take $t$ disjoint copies $H_1,\ldots,H_t$ of the disjoint union of $K_b$ with an independent set of $a-1$ vertices. Denote the two parts of $H_i$ by $C_i$ and $I_i$. Form their complete join: add every possible edge between different factors, retaining all internal edges. As $t\ge2$, the result is connected and has no isolated vertices. It is a cograph by the recursive definition using disjoint unions and complete joins of single vertices.

Every maximal stable set is contained in a single factor. Within that factor it must contain all $a-1$ vertices of $I_i$ and exactly one vertex of $C_i$. In particular, every maximal stable set has size $a$, and every vertex belongs to such a set. Hence $G$ is well-covered, and $\alpha(G)=\sigma_v(G)=a$.

A clique meets a factor in at most $b$ vertices; if it meets $I_i$, it has no other vertex in that factor. An edge internal to $H_i$ lies in $C_i$, and extends to the clique $\bigcup_k C_k$ of size $tb$. For an edge with endpoints in distinct factors, take every vertex of $C_k$ in all the other $t-2$ factors. In each endpoint factor take the whole clique if the endpoint belongs to it, and otherwise take just that endpoint. This gives a clique of size at least $(t-2)b+2$ containing the edge.

There are vertices $x\in I_1$ and $y\in I_2$. They form an edge, but a clique containing both can take no other vertex of $H_1$ or $H_2$, and at most $b$ vertices from each other factor. Its size is at most $(t-2)b+2$. The preceding extension attains that size, proving the exact formula.

Consequently
$$
  \frac{\omega_e(G)\alpha(G)}{|V(G)|}
   = \frac{a[(t-2)b+2]}{t(a+b-1)}
   \longrightarrow a
$$
when $b=t\to\infty$ with $a$ fixed. Conversely, in any graph with $\alpha(G)=a\ge2$, the clique number $\omega(G)$ is strictly smaller than $|V(G)|$, since the graph is not complete. Thus $\omega_e(G)\le\omega(G)<|V(G)|$, and the ratio is strictly smaller than $a$. This proves both the supremum and nonattainment. Letting $a$ grow proves the last assertion.


## Counterexamples to both conjectures

For $a=b=2$ and $t=5$, the construction gives the join of five copies of an edge and an isolated vertex. The resulting graph has $15$ vertices, stability number $2$, and edge-clique covering number $8$. The conjectured inequality fails since $8\cdot2=16>15$. The stronger assertion about disjoint cliques fails for every maximum stable set: two disjoint eight-vertex sets cannot be contained in fifteen vertices.

For the hypergraph formulation, let $r=\omega_e(G)$ and take all $r$-vertex cliques of $G$ as the hyperedges, on the same vertex set. Every edge of $G$ belongs to an $r$-clique by construction, while no pair of nonadjacent vertices belongs to a hyperedge. Hence the graph of pairwise co-membership in hyperedges is exactly $G$. No vertex is isolated, and strong stable sets are exactly the graph stable sets. In particular $\sigma_v(H)=\alpha(H)=a$. The preceding fifteen-vertex example therefore gives an eight-uniform hypergraph with $r\sigma_v(H)=16>15$.

The same sharp supremum holds for the ratio $r\alpha(H)/|V(H)|$ at fixed $\alpha(H)=a\ge2$ in this hypergraph class: the constructed examples approach $a$, and $r<|V(H)|$ for any member, because a hyperedge containing every vertex would force $\alpha(H)=1$. This concerns the source's strong stability convention only, not the weaker convention excluding an entire hyperedge from a stable set.

## Related work

The original 2005 paper already exhibits a ten-vertex B-graph for which the product using the vertex-clique covering parameter $\omega_v$, instead of $\omega_e$, fails [Gitler and Valencia (2005)](https://arxiv.org/abs/math/0510387v1) (p. 7). Its edge-clique covering number is only two; it does not refute Conjecture 2.11. The revised paper also gives an eight-vertex counterexample without the B-graph hypothesis [Gitler and Valencia (2013)](https://arxiv.org/abs/math/0510387v3) (Remark 3.13). The construction above preserves the B-graph hypothesis and controls the largest clique containing even the most restrictive edge by a complete join. Gitler and Valencia's earlier stability bound $\alpha(G)\le\lfloor |V(G)|/2\rfloor$ for B-graphs without isolated vertices [Gitler and Valencia (2005), edge-rings](https://doi.org/10.1081/AGB-200061033) (Corollary 3.4) remains valid.

Entringer, Goddard and Henning [Entringer, Goddard and Henning (1997)](https://doi.org/10.1002/(SICI)1097-0118(199701)24:1%3C21::AID-JGT3%3E3.0.CO;2-L), followed by Galvin [Galvin (2000)](https://doi.org/10.1002/1097-0118(200011)35:3%3C173::AID-JGT2%3E3.0.CO;2-O), studied the different vertexwise question in which every vertex belongs to some clique of size $m$ and some stable set of size $s$. They proved the sharp lower bound $\lceil(\sqrt{m-1}+\sqrt{s-1})^2\rceil$ on graph order. Their minimum-edge reduction for vertex clique coverage also ensures that each edge belongs to an $m$-clique; nevertheless the stable sets need not be maximum. In their extremal split construction each vertex of the independent part $U$, of size $s$, has $m-1$ neighbors in a clique $W$ [Entringer, Goddard and Henning (1997)](https://doi.org/10.1002/(SICI)1097-0118(199701)24:1%3C21::AID-JGT3%3E3.0.CO;2-L) (pp. 21–23). If this construction is a B-graph and $m\ge2$, every vertex of $W$ must have exactly one neighbor in $U$. Indeed, a vertex with at least two such neighbors lies in no stable set of size $s$; a vertex with none would force $\alpha\ge s+1$, while any vertex with a neighbor lies in no stable set of that size. The latter vertices exist because $m\ge2$. In the B-graph case this gives $|W|=s(m-1)$, $\alpha=s$ and $|V|=sm$; indeed $m\le\omega_e$ and $m$-cliques arise at the vertices of $U$, so $\omega_e=m$. There is no strict violation in that family. The complete-join construction instead permits a large minimum edge extension while all maximal stable sets have the same size.

The term 1-extendable graph has recently been used for exactly the class of B-graphs [Bergé et al. (2022)](https://arxiv.org/abs/2204.05809); [Busson, Marin and Watrigant (2025)](https://arxiv.org/abs/2408.14633); those papers address other questions. The result here does not concern the distinct simultaneous local-parameter equality conjecture, Conjecture 2.13 of the 2005 manuscript.

## AI Usage
OpenAI Dot developed the construction and proof, searched the related literature and prepared the note.

## AI Reviewers
An independent OpenAI Dot researcher verified the mathematical proof, the precise source questions and the related literature within the stated scope. No formalization or human review is claimed.


[Bibliography](refs.bib)
