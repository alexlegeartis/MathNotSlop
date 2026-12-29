# Broadcast irredundance is at most ordinary irredundance in trees (2016)

**Alexey Kravatskiy**

## Question and definitions

Mynhardt and Roux, *Dominating and irredundant broadcasts in graphs*, arXiv:1608.00052v1 (2016), Section 6, [Problem 3, p. 18](https://arxiv.org/pdf/1608.00052v1#page=18), ask whether $\operatorname{ir}_b(T)\leq\operatorname{ir}(T)$ for all trees. Their separate equality classification is not addressed.

For a finite simple nontrivial connected graph, $N[x]$ denotes the closed neighborhood and $N[X]$ the union of closed neighborhoods. The private neighborhood of $x\in X$ is $\operatorname{PN}(x,X)=N[x]\setminus N[X\setminus\{x\}]$. Irredundant means every private neighborhood is nonempty; maximal irredundant means inclusion-maximal, and $\operatorname{ir}$ is the least cardinality of such sets.

A broadcast assigns each vertex an integer strength between zero and its eccentricity. A positive-strength vertex (station) covers all vertices within that distance. A dominating broadcast covers all vertices; its cost is the sum of strengths; $\gamma_b$ is the minimum such cost. Irredundant means that decreasing any positive strength by one loses a previously covered vertex. Maximal irredundant means there is no strictly larger coordinatewise irredundant broadcast, and $\operatorname{ir}_b$ is the minimum cost of such broadcasts. Every minimum-cost dominating broadcast is maximal irredundant: decreasing any station loses coverage by minimality, and any larger broadcast has an increased station which could be decreased by one while keeping full coverage. Thus $\operatorname{ir}_b\leq\gamma_b$ as already known.

## Theorem

For every finite nontrivial tree $T$,
$$\operatorname{ir}_b(T)\leq\gamma_b(T)\leq\operatorname{ir}(T).$$
In fact any maximal irredundant set $X$ yields a dominating broadcast of cost at most $|X|$.

**Proof.** Set $U=V(T)\setminus N[X]$. For every $u\in U$, the new vertex is self-private in $X\cup\{u\}$. Since that larger set is not irredundant, some $x\in X$ has nonempty $\operatorname{PN}(x,X)\subseteq N[u]$. The private vertices cannot include $u$ since it is uncovered. There cannot be two such private vertices $p,q$, since $x,p,u,q,x$ would be a cycle. Thus $\operatorname{PN}(x,X)=\{p_x\}$ with $x\sim p_x\sim u$. Also $x$ has an ordinary neighbor in $X$, since otherwise it is self-private. Assign $u$ to one such $x$.

Form the auxiliary graph $H$ on $X$ by joining stations at distance at most two in $T$. For every component $C$, put
$$S_C=N[C]\cup\{u\in U:\ u\text{ is assigned to a station in }C\}.$$
Closed neighborhoods from different components cannot intersect, and every uncovered vertex is assigned once. Hence these sets partition the tree. Each induces a connected subtree $T_C$, since adjacent stations of $H$ have intersecting closed neighborhoods, and each uncovered assigned vertex has a neighbor in $N[C]$. Subtree distances agree with distances in $T$.

Let $k=|C|$. If $k=1$, no uncovered vertex is assigned to its station, because any receiving station has a neighbor in $X$. The station at strength one suffices.

Suppose $k\geq2$. For $a,b\in S_C$, choose associated stations $x,y\in C$: a station covering the vertex if it lies in $N[C]$, otherwise its assigned station. Put $e_a=0$ if covered and $1$ if uncovered, and likewise $e_b$. Then $d(a,x)\leq1+e_a$, $d(b,y)\leq1+e_b$. If $x=y$ then $d(a,b)\leq4\leq2k$. Otherwise take a shortest path $x=x_1,\ldots,x_\ell=y$ in $H[C]$; hence
$$d_T(a,b)\leq2\ell+e_a+e_b.$$
If $\ell\leq k-1$, this is at most $2k$.

If $\ell=k$, the path visits all stations of $C$, and any nonconsecutive edge would shorten it. When $e_a=1$, the original neighbor of $x_1$ in $X$ must be $x_2$, making the first station edge length $1$, rather than the bound $2$, and saving one unit. Similarly $e_b=1$ saves one unit at the last edge. When $k\geq3$ these edges are distinct and the total saving is $e_a+e_b$. When $k=2$ and at most one endpoint is uncovered, the single station edge suffices for that saving. Thus all these cases give $d(a,b)\leq2k$.

If $k=2$ and uncovered vertices are assigned to both stations $x,y$, then $x\sim y$ and each has a singleton private neighborhood. No other station lies within distance two of either. The tree has no triangle, so every neighbor of $x$ other than $y$ is private to $x$, and every neighbor of $y$ other than $x$ is private to $y$. Hence $N[x]\cup N[y]=\{x,y,p_x,p_y\}$. The distinct private neighbors $p_x,p_y$ broadcasting at strength $1$ cover all four, as well as every uncovered vertex assigned to either station, at cost $2$.

In every other case, the diameter of $T_C$ is at most $2k$. A vertex center has eccentricity $\lceil\operatorname{diam}(T_C)/2\rceil\leq k$. It is a valid positive broadcast strength in $T$ because distances agree and the nontrivial subtree contains a whole station neighborhood. This covers $S_C$ at cost at most $k$. Union the broadcasts across the disjoint partition; total cost is at most $\sum_C |C|=|X|$. Minimizing over maximal ordinary irredundant $X$ proves the theorem. □

The two-vertex tree attains equality. If the isolated vertex convention assigns its unique vertex broadcast strength $1$, all three quantities are $1$; the original excludes that case.

## Related Work

Ahmadi et al., *Broadcast irredundance in graphs*, Congressus Numerantium 224 (2015), 17–31, introduced the broadcast parameter. Brewster, Mynhardt and Teshima [2013, Corollary 5.1](https://www.degruyterbrill.com/document/doi/10.2478/s11533-013-0234-8/pdf#page=6) proved the general bound $\gamma_b\leq3\operatorname{ir}/2$ and the sharper bound $\gamma_b\leq\operatorname{ir}$ when some minimum maximal irredundant set has no two-vertex component in its induced graph. The present proof uses components formed by distance at most two and resolves the remaining case for trees. Bouchouika–Bouchemakh–Sopena [arXiv:1906.05089](https://arxiv.org/abs/1906.05089) determined the lower broadcast numbers for paths and cycles. He [WRS-P013452-v1](https://worldresearchstate.com/research/papers/WRS-P013452/v/1/) and [WRS-P013398-v1](https://worldresearchstate.com/research/papers/WRS-P013398/v/1/) address other questions of the same original, namely P1, P4(i) and P5.

## AI Usage
An OpenAI research agent derived the proof and checked the historical question and literature.

## AI Reviewers
An independent OpenAI Dot agent checked every proof case, the precise original wording and relevant prior work. No Lean formalization is claimed.
