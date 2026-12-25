# The original question

For a convex $d$-polytope $P$, a $k$-nucleus is a convex subset of $P$ that meets every $k$-face. On p. 40 of [@bbc], Bezdek, Bisztriczky and Connelly ask whether a $d$-polytope with $2d+1$ facets ($d\ge4$) can have no disjoint $(d-1)$-nuclei. Their Theorem 3 establishes the result with at most $2d$ facets, Theorem 4 treats $2d+1$ when a simple vertex is present, and Remark 3 supplies an obstruction with $2d+2$ facets. Their separate three-dimensional threshold is six (Remark 2).

::: theorem
**Theorem 1**. *Every convex $d$-polytope with at most $2d+1$ facets, $d\ge4$, has two disjoint $(d-1)$-nuclei. Equivalently, it admits an affine hyperplane taking both strict signs on the relative interior of every facet. In the notation of [@bbc], $F_{d-1}(d,d-1)=2d+1$.*
:::

# A facial triple and a matching

::: lemma
**Lemma 1**. *If a $d$-polytope $Q$, $d\ge4$, has $2d+1$ vertices, there are three distinct vertices $T$ on a common two-dimensional face such that the graph of $Q$ after removing $T$ has a perfect matching.*
:::

::: proof
*Proof.* Write $G$ for the graph. By Balinski's theorem [@balinski], it is $d$-connected, in particular has minimum degree $d$.

Two simple vertices cannot have the same neighbors. Indeed, suppose distinct simple vertices $v,w$ share the $d$ neighbors $N=\{n_1,\ldots,n_d\}$. The vectors $n_i-v$ form a basis, and their positive hull is the tangent cone of $Q$ at $v$. The hyperplane $\operatorname{aff}N$ separates the part of $Q$ on $v$'s side (including that hyperplane) into the simplex $\operatorname{conv}(v,N)$: in tangent-cone coordinates this is $\sum_i\alpha_i\le1$. Hence $w$ is strictly on the other side, since $w$ is a vertex outside $\{v\}\cup N$. Applying the same reasoning at $w$ shows $Q=\operatorname{conv}(\{v,w\}\cup N)$, with at most $d+2$ vertices, a contradiction. It follows also that there is no independent set of $d+1$ vertices, since each vertex in such a set would have all its $d$ neighbors in the same complement of size $d$.

Any two distinct intersecting independent $d$-sets intersect in exactly $d-1$ vertices: a common vertex must have at least $d$ neighbors outside their union. Intersection is transitive among these sets, as two intersections of size $d-1$ force an outer intersection of size at least $d-2>0$. Thus the sets split into at most two mutually disjoint classes. Each class has a common core of size at least $d-1$. To see this, write two distinct members as $C\cup\{a\}$ and $C\cup\{b\}$, with $|C|=d-1$. A third member missing an element $c$ of $C$ must be $(C\setminus\{c\})\cup\{a,b\}$. These three independent sets would make $C\cup\{a,b\}$ independent, impossible.

We can choose three vertices $T$ in a common two-face meeting every independent $d$-set. If there are no such sets, choose any such triple; if there is just one class, include a core vertex. With two classes, take a core vertex $x$ of the first and an independent $d$-set $I$ containing it. Among the $d+1$ vertices outside $I$, at most one is not adjacent to $x$. The disjoint second core has at least $d-1$ vertices, so it contains a neighbor $y$ of $x$. Complete the edge $xy$ by one more vertex of any two-face containing that edge.

Let $G'=G-T$, with $2d-2$ vertices. For $U\subset V(G')$, set $s=|U|$ and let $q$ count the odd components of $G'-U$. We check Tutte's condition $q\le s$ [@tutte]. If $s<d-3$, connectivity follows from Balinski, and the even order for $s=0$ gives $q=0$. Otherwise in this case $q\le1\le s$. If $s\ge d-1$, there are at most $s$ remaining vertices. For $s=d-2$, a failure forces $q\ge d$ by parity, so the remaining $d$ vertices form an independent set disjoint from $T$, impossible. Finally, for $s=d-3$, a failure forces $q\ge d-1$ among $d+1$ remaining vertices. At least $d-2\ge2$ of these components are singletons; each such vertex must have its entire neighbor set equal to $U\cup T$, of size $d$. This contradicts the exclusion of simple vertices with the same neighbors. Tutte's theorem yields the matching. ◻
:::

# A linear selection lemma

::: lemma
**Lemma 2**. *Let $A_1,\ldots,A_m$ be nonempty convex polytopes in an affine $m$-space $E$, and let $W_i=\operatorname{span}\{(x,1):x\in A_i\}$ in homogeneous coordinates. Suppose that, for each $j$, the list $W_1,\ldots,W_m,W_j$ satisfies $$\dim\Big(\sum_{i\in I}W_i\Big)\ge |I|$$ for every sublist of slots (counting the repeated slot separately). Then an affine hyperplane strictly bisects all the $A_i$.*
:::

::: proof
*Proof.* The stated dimension condition on a list of subspaces ensures independent vector representatives. Induct on the list length: if a nonempty proper sublist is tight, solve it, quotient by its span and apply the condition to the remaining slots. If there is no such sublist, choose a nonzero vector in the last slot and quotient by its line; all remaining inequalities persist. The one-slot case is immediate.

In particular, for each $j$, the determinant of $m+1$ homogeneous point vectors, one from each $A_i$ and an extra from $A_j$, is not identically zero. This follows by multilinearity from the independent representatives, since homogeneous vectors of the relative interior points span $W_i$. Fix an extra point in $\operatorname{relint}A_j$ giving a nonzero determinant polynomial in the $m$ other points. The choices of these points in their relative interiors for which that polynomial is nonzero form an open dense set. Simultaneously satisfy the finitely many conditions. The $m$ selected points span an affine hyperplane; it contains a relative interior point of every $A_i$ without containing its affine hull, so strictly bisects each of them. ◻
:::

We will use that $\dim W_i=\dim A_i+1$, and that two distinct faces of the same dimension $k$ have distinct affine hulls, hence their homogeneous spans together have dimension at least $k+2$. Indeed, a face is the intersection of its affine hull with the polytope.

# Polarity and the common-hyperplane case

It suffices by [@bbc Theorem 3] to consider exactly $2d+1$ facets. Translate $P$ to contain the origin in its interior and take $Q=P^\circ$. The matching lemma produces $d-1$ ridges $A_1,\ldots,A_{d-1}$ of $P$ corresponding to the matched pairs of vertices of $Q$; their pairs of containing facets are disjoint as label sets. The two-face containing the three unmatched vertices corresponds to a $(d-3)$-face $A_0$, lying in all three remaining facets. (If the two-face has further vertices, this adds incidences and causes no difficulty.) Every facet of $P$ thus contains one of the selected faces.

If the $d$ selected faces affinely span $\mathbb R^d$, apply Lemma 2 with $m=d$. On any proper sublist of the $d+1$ slots, two distinct ridges give homogeneous dimension at least $d$, sufficient for at most $d$ slots; one ridge, with or without $A_0$, has dimension at least $d-1\ge3$, sufficient for at most three slots; $A_0$ alone contributes $d-2\ge2$ for at most two slots. The full list has dimension $d+1$. This gives the desired bisector.

Otherwise the selected faces span an affine hyperplane $H_0$, since the distinct ridges already span at least $d-1$ affine dimensions. It cannot support $P$: if it did, its face would contain all the ridges and have dimension $d-1$, since distinct ridges have distinct hulls. Every matched pair would then include the same facet, contrary to pairwise disjointness. Hence $H_0$ meets the interior and $R=P\cap H_0$ is an $m=d-1$ dimensional polytope.

Each $A_i$, $1\le i\le m$, is a facet of $R$: its containing facet hyperplane in $P$ intersects $H_0$ in $\operatorname{aff}A_i$, so the induced face is exactly $A_i$. Also $A_0$ is a ridge of $R$ by restricting a support hyperplane exposing it. Every facet of $R$ is induced by at least one of the facets of $P$; take an active facet inequality at its relative interior point. The matched facet labels give only the facets $A_1,\ldots,A_m$; any further facet is induced by one of the three unmatched labels and therefore contains $A_0$. As a ridge of $R$ belongs to exactly two facets, $R$ has at most $m+2$ facets.

We now choose $m$ faces in $R$ such that a strict bisector of these faces automatically bisects all $A_i$, including $A_0$.

-   If some $A_i$ contains $A_0$, choose $A_0$ and all $m-1$ other $A_j$. The latter include two distinct facets, so the whole list spans $H_0$. In the duplicated lists of Lemma 2, any facet contributes homogeneous dimension $m$ (sufficient for any proper sublist), and the ridge alone contributes $m-1\ge2$. The full list spans $m+1$.

-   Otherwise, two selected facets $A_i,A_j$ are adjacent: each facet has at least $m$ ridges and hence at least $m$ neighboring facets, while there are at most two unselected facets and $m\ge3$. Choose the ridge $B=A_i\cap A_j$, the ridge $A_0$, and the $m-2$ remaining selected facets. The two ridges are distinct. Their homogeneous spans each have dimension $m-1\ge2$ and together at least $m$, so all proper sublists in Lemma 2 satisfy the dimension condition, also those containing a facet. The full list spans $m+1$: for $m\ge4$ it includes two distinct facets, while for $m=3$ the one remaining facet cannot contain $B$ (a ridge belongs to exactly two facets).

In both cases Lemma 2 supplies a hyperplane within $H_0$ strictly bisecting the chosen faces, hence every $A_i$. Extend its defining affine functional from $H_0$ to $\mathbb R^d$. The extension still takes both signs on every $A_i$, and therefore on the relative interior of every facet containing such a face. This also proves the full-span case's required strictness: sign points can be approximated by points in the relative interior of the containing facet.

# The threshold

Two sufficiently close distinct parallel copies of the resulting plane both meet every facet. Their intersections with $P$ are disjoint nuclei, as in [@bbc Lemma 2]. The old upper obstruction [@bbc Remark 3] is obtained by truncating all $d+1$ vertices of a simplex with sufficiently small cuts. No hyperplane meets all the $d+1$ tiny new facets: otherwise a sequence of ever smaller cuts and such hyperplanes would limit to a hyperplane through all the affinely independent vertices (normalize the plane normals to unit length). There are $2d+2$ facets. This proves the claimed sharp threshold and answers the exact existence question negatively.

The original paper's pair-matching method is credited; the new argument handles the additional facet and the general-position obstruction. Targeted searches of literature from 2025 onward and the complete Left to Solve export found no matching resolution; absolute priority is not asserted. No other threshold $F_j(d,k)$ is claimed.

# AI Usage {#ai-usage .unnumbered}

The research and draft were generated by OpenAI Dot using an AI geometry research agent.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate coordinating OpenAI Dot agent independently checked the original source, the dual matching lemma, the linear selection proof, all degenerate-section cases and the conclusion, on 25 December 2026. No formal proof verification is claimed.
