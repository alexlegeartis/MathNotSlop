# Sharp Circumference Bounds for Directed Tree-width and Kelly-width (2014)

Alexey Kravatskiy

Research led by OpenAI Dot

The directed tree-width of a finite digraph is at most its circumference minus one, and its Kelly-width is at most its circumference. These are the two remaining bounds in Kintali's Conjecture 3; its DAG-width inequality was proved by Bang-Jensen and Larsen. Both bounds are sharp. A single depth-first search controls arbitrary excursions from descendant subtrees and the filled arcs in a directed elimination ordering.

## Original question

In [Kintali (2014/2017)](https://arxiv.org/abs/1401.2662), [Conjecture 3, p. 2 of the 2014 preprint](https://arxiv.org/pdf/1401.2662v1#page=2), Shiva Kintali states:
> For a digraph $G$,
> - $\operatorname{dtw}(G)\leq\operatorname{circ}(G)-1$.
> - $\operatorname{dgw}(G)\leq\operatorname{circ}(G)$.
> - $\operatorname{kw}(G)\leq\operatorname{circ}(G)$.

The digraphs are finite and simple, with no loops, but may have digons. The circumference is the maximum length of a simple directed cycle, with value $1$ in the acyclic case. The middle inequality is already [Bang-Jensen–Larsen (2015/2016)](https://arxiv.org/abs/1502.03241) (Theorem 3.1). We prove the other two.

## Theorem and depth-first search

Let $G$ be a nonempty finite simple digraph and put $c=\operatorname{circ}(G)$. Then
$$
\operatorname{dtw}(G)\leq c-1,\qquad
\operatorname{kw}(G)\leq c.
$$
The bounds are sharp for every $c\geq1$.

By [Kintali (2014/2017)](https://arxiv.org/abs/1401.2662) (Theorem 6), both widths are the maxima of their values over the strongly connected components, as is the circumference with the stated convention. We may therefore assume that $G$ is strongly connected. The singleton has widths $0$ and $1$, respectively, so suppose that $G$ has at least two vertices.

Run ordinary directed depth-first search (DFS) from any root $r$. Its search tree $T$ spans $G$ and is directed away from $r$. Write $T_v$ for the descendant subtree of $v$, including $v$, and $d_T(a,b)$ for the number of edges from an ancestor $a$ to a descendant $b$.

Immediately before discovering $v$, let $F$ be the set of already finished vertices and $A$ the current recursion stack, consisting of the strict ancestors of $v$. When $v$ finishes, the finished set is $F\cup V(T_v)$ and the stack after popping $v$ is again $A$. Let $U$ be the vertices still undiscovered at that instant. No arc goes from $F$ to $V(T_v)\cup U$: those vertices were undiscovered immediately before discovering $v$, whereas all outgoing arcs from $F$ had already been inspected. Similarly, no arc goes from $V(T_v)$ to $U$.

Consequently any directed walk that leaves $V(T_v)$ and subsequently returns must encounter a vertex of $A$ outside that subtree. Indeed its first outside vertex is in $F$ or $A$, and a walk in $F$ cannot enter $V(T_v)$ or $U$ without first reaching $A$.

## Directed tree-width

We use the arboreal decomposition of [Johnson–Robertson–Seymour–Thomas (2001)](https://doi.org/10.1006/jctb.2000.2031). Its node bags partition the vertices and its tree-arc guards make their downstream regions normal: a region is $X$-normal if it is disjoint from $X$ and no directed walk in $G-X$ starts and ends in the region but leaves it. The width is the largest cardinality of a node bag together with all its incident guards, minus one.

For every nonroot vertex $v$, use the guard
$$
X_v=\{a:\ a\text{ is a strict ancestor of }v,\ d_T(a,v)\leq c-1\}
$$
on the tree arc entering $v$. Give each node $v$ the singleton bag $\{v\}$.

Suppose that a directed walk starts and ends in $V(T_v)$, leaves that region and avoids $X_v$. During an outside excursion, take its last subtree vertex $x$ before departure and the first strict ancestor $a$ of $v$ encountered before returning; the DFS property guarantees that such an ancestor exists. Loop erasure gives a simple directed path $Q$ from $x$ to $a$ with interior outside $V(T_v)$ and outside the ancestor set $A$. The tree path from $a$ to $x$ has interior in $A\cup V(T_v)$ and hence is internally disjoint from $Q$. Together they form a simple directed cycle. Its length is at least $d_T(a,v)+1$, because $d_T(a,x)\geq d_T(a,v)$ and $Q$ has at least one edge. Thus $d_T(a,v)\leq c-1$, contrary to avoidance of $X_v$. This proves normality for every downstream region, in the directed-walk sense.

Set $X_r=\varnothing$. For a child $w$ of $v$, the guard $X_w$ lies in $\{v\}\cup X_v$, since the distance from a strict ancestor of $v$ to $w$ is one more than its distance to $v$. The same containment holds for the incoming guard at $v$. Consequently the node bag and all incident guards have union contained in $\{v\}\cup X_v$, whose cardinality is at most $c$. The resulting arboreal decomposition has width at most $c-1$.

## Kelly-width

Hunter and Kreutzer [Hunter–Kreutzer (2008)](https://www.cs.ox.ac.uk/people/stephan.kreutzer/Publications/07-tcs-kelly.pdf) (Definition 1 and Theorem 9) characterize Kelly-width at most $k+1$ by the existence of a directed elimination ordering of width at most $k$. At deletion of a vertex $u$, add the arc $p\to q$ for every distinct surviving in-neighbor $p$ and out-neighbor $q$ of $u$. The ordering's width is the maximum filled outdegree of a vertex when deleted.

We use increasing DFS finishing order. By [Hunter–Kreutzer (2008)](https://www.cs.ox.ac.uk/people/stephan.kreutzer/Publications/07-tcs-kelly.pdf) (Lemma 2), the arcs between distinct surviving vertices are exactly those with an original directed path whose internal vertices have already been deleted. This also follows by induction: concatenating two witnesses through the newly removed vertex and erasing loops gives a witness for each new arc. Conversely a simple witness path either avoids that vertex or splits there into two earlier witnesses.

Consider the deletion of $v$. All earlier finished vertices have been removed, while the other surviving vertices are its strict ancestors $A$ and the undiscovered vertices $U$ at the instant $v$ finishes. No original arc goes from $v$ or an earlier finished vertex into $U$, since outgoing arcs are inspected before a vertex finishes. Hence any witness path from $v$ to a surviving vertex, through earlier deleted vertices, must end in a strict ancestor $a$ of $v$. The tree path from $a$ to $v$ has only surviving vertices, so it is internally disjoint from that witness path. Their union is a simple directed cycle of length at least $d_T(a,v)+1$. Therefore each filled outneighbor of $v$ belongs to the closest $c-1$ strict ancestors of $v$. Its filled outdegree is at most $c-1$. This applies also at the root, whose outdegree at deletion is zero.

The ordering has width at most $c-1$, so Hunter and Kreutzer's characterization gives $\operatorname{kw}(G)\leq c$.

For sharpness, take the complete bidirected graph on $c$ vertices; its circumference is $c$ for $c\geq2$, and is $1$ for the singleton. Its directed tree-width equals the ordinary tree-width $c-1$ of the underlying clique, and its Kelly-width is one more [Kintali (2014/2017)](https://arxiv.org/abs/1401.2662), [Hunter–Kreutzer (2008)](https://www.cs.ox.ac.uk/people/stephan.kreutzer/Publications/07-tcs-kelly.pdf). Both bounds are attained.

## Related work

Kintali's own Theorems 8, 10 and 12 use DFS and the length bound for a cycle formed from a tree path and a backward arc. His estimates are $c+1$. The argument above uses the first ancestor reached during an arbitrary excursion, including excursions through already finished branches, and a uniform window of $c-1$ ancestors. The same separation at finishing time bounds the surviving outneighbors in the established Hunter–Kreutzer elimination model. We do not claim the introduction of DFS or the filled-path characterization.

Bang-Jensen and Larsen [Bang-Jensen–Larsen (2015/2016)](https://arxiv.org/abs/1502.03241) (Theorem 3.1 and Corollary 3.3) proved the sharp DAG-width bound and deduced $\operatorname{dtw}(G)\leq3c+1$, rather than the first bound of Conjecture 3. Lopes and Sau [Lopes–Sau (2025)](https://arxiv.org/abs/2508.13830) (Proposition 22 and Lemma 23, p. 23 of the preprint) still use Kintali's earlier $c+1$ bound. The survey chapter [Kreutzer–Kwon (2018)](https://doi.org/10.1007/978-3-319-71840-8_9) cites Kintali's paper; its full text was not accessible for comparison. No assertion of exhaustive priority is made. The contribution here is confined to the first and third inequalities of the original conjecture.

## AI Usage

OpenAI Dot selected and screened the question and developed the mathematical argument.

## AI Reviewers

A separate OpenAI research agent independently checked the original statement, the complete width arguments, sharpness and available related literature.

## References

- [Kintali (2014/2017)](https://arxiv.org/abs/1401.2662)
- [Johnson–Robertson–Seymour–Thomas (2001)](https://doi.org/10.1006/jctb.2000.2031)
- [Hunter–Kreutzer (2008)](https://www.cs.ox.ac.uk/people/stephan.kreutzer/Publications/07-tcs-kelly.pdf)
- [Bang-Jensen–Larsen (2015/2016)](https://arxiv.org/abs/1502.03241)
- [Lopes–Sau (2025)](https://arxiv.org/abs/2508.13830)
- [Kreutzer–Kwon (2018)](https://doi.org/10.1007/978-3-319-71840-8_9)
