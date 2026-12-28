# Connected claw-free adverse graphs without convex quadratic stability number (2002)

Cardoso and Luz asked whether a claw-free adverse graph can fail to have convex quadratic stability number. We construct connected line graphs that satisfy even their earlier technical definition of claw-free-adverse, with least adjacency eigenvalue −2. The smallest displayed example has 33 vertices, quadratic optimum 8 and independence number 7. The construction settles the claw-free existence question separately from Nistal's earlier refutation of the unrestricted adverse-graph conjecture.

## Question and scope
Let $A_G$ be the adjacency matrix of a finite simple graph $G$ with at least one edge. Write $\tau=-\lambda_{\min}(A_G)$, and let
$$
 v(G)=\max_{x\ge0}\left(2{\bf1}^{T}x-x^{T}(I+A_G/\tau)x\right).
$$
A $Q$-graph is one for which this quadratic upper bound equals the independence number $\alpha(G)$. In the modern formulation, an adverse graph is noncomplete, has no isolated vertices, has integer $\lambda_{\min}(A_G)$ and $v(G)$, and preserves both quantities on deleting the open neighborhood of any vertex.

The expanded July 2002 report of Cardoso and Luz [Cardoso–Luz (2002), pp. 13, 18–19](https://sweet.ua.pt/dcardoso/WebReports/CardLuz01.ps) asks about existence of an adverse or claw-free-adverse graph that is not a $Q$-graph. Their technical claw-free-adverse definition uses $\tau=2$, equations (8)–(11), and two further conditions: every pair of distinct vertices is incomparable in the vicinal preorder $p\preceq q$ if $N(p)\subseteq N[q]$, and every vertex is the middle vertex of an induced five-vertex path. Cardoso's January 2004 talk [Cardoso (2004), slide 29, question (4)](https://sweet.ua.pt/dcardoso/Slides/Cardoso04_1.pdf) explicitly asks whether such non-$Q$ adverse graphs exist even when claw-free. The unrestricted statement was formulated again [Cardoso–Luz (2014), Section 4](https://sweet.ua.pt/dcardoso/WebReports/CardosoLuz_JOCO2014.pdf) and repeated as Conjecture 4.2 in the 2018 survey [Cardoso (2018), p. 12](https://arxiv.org/abs/1811.05516).


> It is an open problem to know if there exists an adverse or claw-free-adverse graph without convex-QP stability number.
>
> [Cardoso–Luz (2002), p. 19](https://sweet.ua.pt/dcardoso/WebReports/CardLuz01.ps).

Nistal [Nistal (2026)](https://conjectures.nist.al/results/cardoso-adverse-graphs/) already disproved the unrestricted conjecture on December 2, 2026, using cyclic Latin-square graphs with least adjacency eigenvalue $-3$. Those graphs are not claw-free: in the order-$q$ cyclic table, the cells $(0,1),(2,0),(3,q-3)$ are pairwise nonadjacent neighbors of $(0,0)$, for every even $q\ge6$. The present note addresses only the earlier explicit claw-free existence question and its technical conditions. The unrestricted conjecture is credited to the prior refutation.

## Construction
**Theorem.** For every odd integer $r\ge3$, there is a connected line graph $G_r$ on $11r$ vertices which is claw-free-adverse in the technical 2002 sense and satisfies
$$
 \lambda_{\min}(A_{G_r})=-2,\qquad v(G_r)=\frac{5r+1}{2},\qquad \alpha(G_r)=2r+1.
$$
In particular it is not a $Q$-graph.

Take $r$ disjoint copies $C_1,\ldots,C_r$ of the complete graph $K_5$, designate one vertex $a_i$ in each, and add one new vertex $z$ and the $r$ edges $za_i$. Call the resulting connected graph $H_r$ and let $G_r=L(H_r)$, its line graph. A line graph has one vertex per edge of the original graph, with adjacency when two edges have a common endpoint. The root graph $H_r$ has $n=5r+1$ vertices and $m=11r$ edges. A matching contains at most one edge incident with $z$ and at most two edges internal to each $C_i$. This upper bound $2r+1$ is attained by choosing $za_1$ together with two disjoint internal edges of each clique (avoiding $a_1$ in the first). Hence
$$
 \alpha(G_r)=2r+1<n/2 .
$$
The graph $G_r$ is connected, noncomplete and has no isolated vertices. It is claw-free because the neighbors of any line-graph vertex split into two cliques, one for each endpoint of its root edge.

## Fractional matchings and the quadratic bound
A fractional perfect matching assigns nonnegative edge weights so that their sum at every vertex is one. An ordinary perfect matching provides such weights. In an odd complete graph of order at least three, weight $1/2$ on the edges of a cycle through every vertex, and zero on other edges, also provides such weights.

The root graph $H_r$ has a fractional perfect matching: weight $za_1$ by one, match the remaining four vertices of $C_1$ in pairs, and take a half-weight five-cycle in each other clique. More importantly, $H_r-\{u,v\}$ has a fractional perfect matching whenever $uv$ is an edge. If $uv=za_i$, the deletion leaves one $K_4$ and $r-1$ copies of $K_5$. Use the preceding matchings and cycles. If $uv$ is internal to $C_i$, half-weight the remaining triangle in that clique, use $za_j$ with weight one for a different $j$, match the remaining $K_4$ in $C_j$, and half-weight a five-cycle in every other clique. All omitted edge weights are zero, so these assignments meet every incidence constraint.

The relation between line graphs, perfect matchings and equality in the quadratic bound was established by Cardoso [Cardoso (2001)](https://doi.org/10.1023/A:1017969603632) and is recalled in Cardoso and Cvetković [Cardoso–Cvetković (2006), Theorem 5.1](https://doiserbia.nb.rs/img/doi/0561-7332/2006/0561-73320631041C.pdf). For the precise fractional value here, we use the elementary incidence identity. Let $F$ have $n_F$ vertices and $m_F>n_F$ edges, and let $B$ be its unoriented vertex-edge incidence matrix. Then
$$
 B^{T}B=2I+A_{L(F)}.
$$
The matrix on the left is positive semidefinite and singular, so $\lambda_{\min}(A_{L(F)})=-2$. For any nonnegative edge weights $x_e$, write $s_u=\sum_{e\ni u}x_e$. The quadratic objective with $\tau=2$ is
$$
 2\sum_e x_e-\tfrac12\sum_u s_u^2
 =\frac{n_F}{2}-\tfrac12\sum_u(s_u-1)^2.
$$
It follows that $v(L(F))=n_F/2$ whenever $F$ has a fractional perfect matching. Applying this to $H_r$ gives the claimed integer value $(5r+1)/2$ and least eigenvalue $-2$.

Let $i$ be the vertex of $G_r$ corresponding to edge $uv$ of $H_r$. Deleting its open neighborhood removes all other edges incident with $u$ or $v$. Thus
$$
 G_r-N_{G_r}(i)\cong K_1\sqcup L(H_r-\{u,v\}).
$$
The residual root graph has $5r-1$ vertices. If $uv$ is one of the edges $za_i$, exactly $r+4$ edges are removed, leaving $10r-4$. Otherwise at most eight edges are removed, leaving at least $11r-8$. Both residual edge counts exceed $5r-1$ for $r\ge3$. Its line graph therefore still has least eigenvalue $-2$, which is unchanged by the isolated vertex. The residual root graph has a fractional perfect matching by the construction above. The quadratic objective at $\tau=2$ separates over components; the isolated vertex contributes exactly $\max_{x\ge0}(2x-x^2)=1$. Consequently
$$
 v(G_r-N_{G_r}(i))=1+\frac{5r-1}{2}=\frac{5r+1}{2}.
$$
This holds for every $i$. With the ambient graph in equations (8)–(11) of [Cardoso–Luz (2002)](https://sweet.ua.pt/dcardoso/WebReports/CardLuz01.ps) equal to $G_r$ itself, equations (8) and (9) are identities and equations (10) and (11) are exactly these two invariances.

## The two additional claw-free-adverse conditions
It remains to verify the two extra properties imposed in the 2002 report.

First, the vicinal preorder has no comparable distinct vertices. Let $e,f$ be different edges of $H_r$. If they share an endpoint, take the endpoint $u$ of $e$ not on $f$. Since every root vertex has degree at least three, there are at least two edges at $u$ other than $e$. At most one of them meets $f$, because $e$ already joins $u$ to their shared endpoint. Choose one $g$ not meeting $f$. If $e,f$ are disjoint, take an endpoint of $e$ belonging to a clique $C_i$; its degree is at least four. There are at least three edges at that endpoint other than $e$, and at most two meet $f$. Again choose $g$ not meeting $f$. In both cases $g$ represents a neighbor of $e$ which is outside the closed neighborhood of $f$. This works for every ordered pair $e,f$, and proves that the Dilworth number of the vicinal preorder equals $|V(G_r)|$.

Second, every root edge is the middle edge of a simple five-edge path. For an internal edge $uv$ of $C_i$ not incident with the designated vertex, choose the remaining distinct vertices $w,t$ of $C_i$ other than $a_i,u,v$, and use
$z,a_i,u,v,w,t$.
For an internal edge $a_i u$, choose $j\ne i$ and distinct ordinary vertices $u,v,w$ in $C_i$, using
$a_j,z,a_i,u,v,w$.
For an edge $za_i$, choose $b_j\in C_j-\{a_j\}$ for $j\ne i$ and distinct ordinary vertices $v,w$ of $C_i$, using
$b_j,a_j,z,a_i,v,w$.
In each case the five consecutive root edges induce a five-vertex path in the line graph: consecutive edges share an endpoint, whereas nonconsecutive edges are disjoint. The chosen vertex of $G_r$ is its midpoint.

Thus $G_r$ satisfies all six technical conditions and is claw-free-adverse. Since $v(G_r)-\alpha(G_r)=(r-1)/2>0$, it answers the explicit claw-free existence question negatively for the proposed equality. For $r=3$ the graph has 33 vertices, $v=8$ and $\alpha=7$. No minimal-order claim is made. The connected examples give an unbounded gap, but an unbounded gap without connectedness would follow from disjoint unions of earlier unrestricted counterexamples and is not claimed as a separate discovery.

## Related Work

Nistal's earlier unrestricted disproof and the exact relationship to the earlier claw-free question are given above. The construction uses line graphs and the previously established fractional-matching characterization. It does not claim the unrestricted conjecture as a new result.

## AI Usage

OpenAI Dot developed the line-graph construction, fractional-matching proof and exact invariance argument.

## AI Reviewers

Independent OpenAI Dot review verified the mathematical proof and recovered the older scoped question and its technical conditions. An independent literature review identified Nistal's previous unrestricted counterexamples; the final note expressly credits those results and addresses only the claw-free residual. No human peer review or Lean formalization is claimed.
