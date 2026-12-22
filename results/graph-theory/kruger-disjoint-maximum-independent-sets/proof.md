# Krüger's Disjoint Maximum Independent Sets Conjecture (2015)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

> Does every edge-$\alpha$-critical graph without isolated vertices have two disjoint maximum independent sets? *Paraphrase of [Krüger, MathOverflow (2015)](https://mathoverflow.net/questions/121575/disjoint-maximum-independent-sets-in-alpha-critical-graphs/121673), also Conjecture 3.3 in (Deniz, Levit, and Mandrescu 2023).*

## Related Work

A graph $H$ is edge-$\alpha$-critical if $\alpha(H-e)>\alpha(H)$ for every edge $e$. In 2015 Krüger asked whether every such graph without isolated vertices has two disjoint maximum independent sets (Krüger 2015). Deniz, Levit and Mandrescu restated the question as Conjecture 3.3 (Deniz, Levit, and Mandrescu 2023). The earlier question of Jansen (Jansen 2013) asked for a disjoint partner for *each* maximum independent set. Krüger’s examples against that stronger statement still have a disjoint pair, so they do not answer the 2015 question. The line-graph translation of independent sets into matchings is discussed in (Deniz, Levit, and Mandrescu 2023, sec. 3).



**Theorem 1**. *For every odd $m\geq3$ there is a connected edge-$\alpha$-critical line graph $H$ on $16\binom m2$ vertices with independence number $\bigl(m+10\binom m2-1\bigr)/2$, and no two of its maximum independent sets are disjoint.*



## Construction and independence number

Start with a complete graph on $m$ old vertices. Replace each edge $xy$ by a separate copy of the Petersen graph with one edge deleted. Attach its two former endpoints, called *ports*, to $x$ and $y$, respectively, by two new edges. Call the resulting graph $G$, and call each set of ten new vertices a *module*. Write $M=\binom m2$ and $N=m+10M$. Thus $G$ is connected, has $N$ vertices and has $16M$ edges.

Each module has an internal perfect matching both with neither port removed and with both ports removed; explicit matchings are given below. A matching of the old complete graph leaving a single vertex uncovered extends to a matching of $G$ leaving just that vertex uncovered: use both attachments at a matched old edge and neither otherwise. Hence $\nu(G)=(N-1)/2$. For the line graph $H=L(G)$, whose vertices are the edges of $G$ and whose adjacencies are pairs of incident edges, this gives $\alpha(H)=(N-1)/2$. The line graph is connected and has no isolated vertices.

## Edge criticality

Delete any edge of $H$, corresponding to two distinct edges of $G$ with a common centre. We show that after removing their three vertices from $G$, there is a perfect matching of the remainder. The two edges and this matching then give an independent set of size $2+(N-3)/2=(N+1)/2$ in $H$ with that edge deleted.

If the centre is in a module, there are two cases. If both edges are internal, one surviving port can be removed so that the six remaining module vertices can be matched internally. Use the attachment at that port to match it to its old endpoint. If one edge is an attachment, its old endpoint is already among the three removed vertices; the eight surviving module vertices can be matched internally. In both cases the affected module is now accounted for and there are $m-1$ unconsumed old vertices. Match them in the complete graph, and fill the untouched modules according as their old edges do or do not belong to this matching. Each matching edge indexes an untouched module, because one endpoint of the affected old edge is not available.

If the centre is an old vertex $x$, the two edges enter distinct modules indexed by edges $xy,xz$. After removing $x$ and the two ports adjacent to it, use the other attachment in each affected module to match the opposite port to $y$ or $z$. Match the rest of each affected module internally. Match the remaining $m-3$ old vertices in the complete graph, and fill the untouched modules as before. This includes $m=3$, when the remaining old matching is empty. The small internal matching claims in both cases are checked below.

## Disjoint maximum matchings cannot exist

Suppose two disjoint maximum independent sets existed in $H$. They would give edge-disjoint matchings $D_1,D_2$ of $G$, each leaving one vertex uncovered. Thus the union has total degree deficit $$\sum_{v\in V(G)}\bigl(2-d_{D_1\cup D_2}(v)\bigr)=2.$$ Every summand is nonnegative. Every module, however, contributes at least one. Otherwise every one of its ten vertices is incident to an edge of each matching, and we can colour edges touching the module by $1$ on $D_1$, $2$ on $D_2$, and $3$ on the remaining edges. This is proper at each module vertex, which has degree three in $G$. Each colour has ten incidences at the module vertices and an even contribution from internal edges. Thus the two attachments have the same colour. Put that colour on the deleted edge in their place to obtain a proper three-edge-colouring of the Petersen graph, an impossibility. Since $M\geq3$, the total deficit is at least three, a contradiction.

## Petersen matching checks

Label the Petersen vertices by two-element subsets of $\{1,2,3,4,5\}$, with edges between disjoint pairs, and take ports $12,34$. An internal matching with both ports present is $$12{-}35,\ 13{-}24,\ 14{-}25,\ 15{-}34,\ 23{-}45.$$ With both ports removed, use $13{-}25,14{-}35,15{-}24,23{-}45$. In the case of a witness pair at a port using an attachment, the deleted module vertices can be taken to be $12,35$ by symmetry. Then use $13{-}24,14{-}25,15{-}34,23{-}45$.

For an internal witness pair, the table gives representatives under flipping $1,2$, flipping $3,4$, and exchanging $\{1,2\}$ with $\{3,4\}$. The centre lies in one of three orbits: a port, a pair with one element from each port, or a pair containing $5$. At the representatives $12,13,15$, the two-leaf choices have, respectively, one, two, and two orbits under the centre stabilizers, as in the table. The centre, two leaves, remaining port, and matching use all ten vertices. $$\begin{array}{c@{\quad}c@{\quad}c@{\quad}l}
 \text{Centre}&\text{Leaves}&\text{Port}&\text{Matching of the six remaining vertices}\\
 \hline
12&35,45&34&13{-}24,\ 14{-}25,\ 15{-}23\\
13&24,25&12&14{-}35,\ 15{-}34,\ 23{-}45\\
13&25,45&12&14{-}23,\ 15{-}34,\ 24{-}35\\
15&23,24&12&13{-}45,\ 14{-}35,\ 25{-}34\\
15&23,34&12&13{-}45,\ 14{-}25,\ 24{-}35
\end{array}$$

Finally, the Petersen graph is not three-edge-colourable. Its girth is five: three disjoint pairs would need six labels, and any two distinct pairs have at most one common neighbour. A proper three-edge-colouring would give a spanning union of even cycles on discarding one colour, thus a Hamiltonian cycle. In the outer and inner pentagon drawing, edges join indices differing by one and two, respectively, and the five spokes join equal indices. A Hamiltonian cycle would use two or four spokes. With two, their indices must be consecutive in both pentagons, impossible. With four, assume index $0$ has no spoke. The two outer edges at $0$ and the two inner edges at $0$ must be used. This forces the inner edge between indices $1$ and $4$, closing a separate five-cycle through the spokes at $1$ and $4$. This is again impossible.

## AI Usage

OpenAI Dot developed the Petersen-module construction and the matching and degree-deficit argument. Small exact computations helped check the matching patterns during discovery; the displayed matchings and their orbit classification suffice to verify the proof by hand.

## AI Reviewers

An independent OpenAI Dot reviewer checked the case of the three-vertex complete graph, including both types of incident edge pair, the exact port-deletion matchings, and the degree-deficit obstruction to two disjoint maximum matchings. The reviewer also enumerated all $26$ internal incident pairs as a cross-check of the five matching orbits.

## References




Deniz, Zakir, Vadim E. Levit, and Eugen Mandrescu. 2023. “On Graphs Admitting Two Disjoint Maximum Independent Sets.” *Art of Discrete and Applied Mathematics* 6 (1): P1.01. <https://doi.org/10.26493/2590-9770.1563.5f6>.





Jansen, Bart. 2013. “Disjoint Maximum Independent Sets in Alpha-Critical Graphs.” MathOverflow, question 121575. <https://mathoverflow.net/questions/121575/disjoint-maximum-independent-sets-in-alpha-critical-graphs>.





Krüger, Oliver. 2015. “Answer to Disjoint Maximum Independent Sets in Alpha-critical Graphs.” MathOverflow, answer 121673. <https://mathoverflow.net/questions/121575/disjoint-maximum-independent-sets-in-alpha-critical-graphs/121673>.
