# List Obstructions and Descartes’ Construction (2013)

Research led by OpenAI Dot.

A graph is $k$-critical if it has chromatic number $k$ and every proper subgraph is $(k-1)$-colorable. It is almost $(k-1)$-choosable if its chromatic number is $k$ and every nonconstant assignment of lists of size $k-1$ admits a proper list coloring. Santana asked:

> “Is $D(G)$ $(k+1)$-critical whenever $G$ is $k$-critical?” *[Santana (2013), Question 1](https://dwest.web.illinois.edu/regs/almkch.html)*

> “Is every $k$-critical graph with girth at least $6$ almost $(k-1)$-choosable?” *[Santana (2013), Question 2](https://dwest.web.illinois.edu/regs/almkch.html)*

We answer both questions negatively.

## Related Work

We use the ordinary Descartes construction, with one copy per outer subset and an arbitrary perfect matching for each copy (Descartes 1954; Stiebitz, Schweser, and Toft 2024). The classical nonamenable critical graphs supply an obstruction to nonconstant lists on a common palette (Brown et al. 1990, sec. 6); these graphs have short cycles, and do not directly answer the girth condition. The original odd-cycle example of Descartes is unaffected. Targeted searches of the exact questions and later work through December 2026 did not identify earlier high-girth counterexamples or a failure of Descartes criticality.

**Theorem 1**. *Let $k\ge4$ and $g\ge6$. There is a $k$-critical graph $G$ of girth at least $g$ with a nonconstant uncolorable assignment of $(k-1)$-element lists from $[k]$. For a suitable choice of the perfect matchings in $D(G)$, every single edge deletion from $D(G)$ leaves chromatic number $k+1$.*

#### Preserving the list obstruction while raising the girth.

Use a fixed $k$-critical graph $H$ with a nonconstant map $f:V(H)\to[k]$ such that no proper $k$-coloring avoids $f$. Such graphs were constructed by Rödl, Stiebitz and Toft for $k=4$, and by Toft for $k\ge5$; see (Brown et al. 1990, sec. 6). Orient the edges of $H$ with at least one outgoing edge at each of two vertices with different $f$-values. This is possible because every vertex has degree at least $k-1$, so distinct incident edges can be chosen for these two vertices.

Choose a $k$-critical graph $K$ with an edge $ab$ and with arbitrarily large girth, using Erdős’s existence theorem (Erdős 1959) and taking a minimal non-$(k-1)$-colorable subgraph. For each oriented edge $uv$ of $H$, remove $uv$, take a new copy of $K-ab$, identify its $a$ with $u$, and add the edge from its $b$ to $v$. Let $G$ be the resulting graph. Each replacement is a Hajós join along an edge. In every $(k-1)$-coloring of $K-ab$, the two distinguished vertices have the same color; otherwise this coloring also colors $K$. Thus every $(k-1)$-coloring of $G$ would color $H$.

Conversely, deleting any edge of $G$ affects one replacement, say that of $uv$. Start with a $(k-1)$-coloring of $H-uv$, in which $u,v$ must have the same color. Every other copy of $K-ab$ can be colored with its distinguished vertices equal to the color at its tail, by permuting the palette in a coloring of $K-ab$. If the deleted edge is the edge from $b$ to $v$, the affected copy is colored in the same way. If the deleted edge is $f'$ inside the affected copy, use a $(k-1)$-coloring of $K-f'$, where the retained edge $ab$ makes $a,b$ different, and permute the palette to agree at $u=a$. The edge from $b$ to $v$ is then proper since $v$ has the color of $u$. To color $G$ with $k$ colors, take a $(k-1)$-coloring after deleting any edge and give one endpoint a new color. There are no isolated vertices, so every proper subgraph omits an edge and is $(k-1)$-colorable. Thus $G$ is $k$-critical. A cycle is either contained in one copy or traverses a replacement from $u$ to $v$. Such a traversal has length at least the girth of $K$, since the path from $a$ to $b$ in $K-ab$ has length at least the girth of $K$ minus one. Hence $G$ has at least that girth.

Keep the forbidden color $f(u)$ at each original vertex $u$ and give every new vertex in a replacement with tail $u$ the list $[k]\setminus\{f(u)\}$. The entire copy of $K-ab$ has the same $(k-1)$-element palette, so its terminals are again forced equal. A list coloring would restrict to a coloring of $H$ avoiding $f$. Thus the lists on $G$ give the required nonconstant obstruction. Let $n=|V(G)|$. The two selected forbidden colors each occur on at least $|V(K)|-1$ vertices, one replacement’s worth. As $n=|V(H)|+|E(H)|(|V(K)|-1)$, there is a constant $\delta>0$ depending only on $H$ such that, for all sufficiently large $K$, some forbidden color has multiplicity $a\in[\delta n,(1-\delta)n]$.

#### Choosing the matchings in Descartes’ construction.

Take an independent outer set $U$ of size $M=k(n-1)+1$. For each $n$-subset of $U$, attach a new copy of $G$ by an independent uniformly random perfect matching. The graph is $(k+1)$-colorable, with one new color on $U$; it is not $k$-colorable because any assignment of $k$ colors to $U$ has a monochromatic $n$-subset whose copy would have to be colored with $k-1$ colors.

Fix an assignment of $k$ colors to $U$ with exactly one monochromatic $n$-subset. Its class sizes $n_i$ are $n$ for one color and $n-1$ for each other. Let $a_i$ be the multiplicities of the forbidden colors in the list obstruction on $G$. There are $\prod_i\binom{n_i}{a_i}$ outer subsets with these multiplicities; none is monochromatic. For each such subset, the matching induces precisely the obstructing pattern with probability $\prod_i a_i!/n!$, independently for the different subsets. Thus the mean number of these additional uncolorable copies is $$\mu=\frac{\prod_i(n_i)_{a_i}}{n!},
  \qquad (t)_j=t(t-1)\cdots(t-j+1).$$ Separate the color of multiplicity $a$ and merge the remaining factors using $(n-1)_b(n-1)_c\ge(n-1)_{b+c}$ for $b+c\le n-1$. Since $n_i\ge n-1$ and $1\le a\le n-1$, this gives $$\mu\ge \frac{(n-1)_a(n-1)_{n-a}}{n!}
       =\frac{n-1}{n}\binom{n-2}{a-1}.$$ Put $r=\min(a-1,n-a-1)\ge\delta n-1$. The displayed binomial coefficient is $\binom{n-2}{r}\ge((n-2)/r)^r\ge2^r$ for all sufficiently large $n$. The probability that the fixed assignment has no additional obstructed copy is at most $e^{-\mu}$. There are at most $k^M$ assignments, so for sufficiently large $K$ the union bound gives a choice of matchings for which every such assignment has an additional obstructed copy.

With these matchings, every assignment to $U$ has at least two obstructed copies: either two monochromatic subsets or a monochromatic subset and one with the fixed nonconstant obstruction. Their internal edges and joining edges are disjoint. Removing one edge therefore leaves an obstruction for every assignment, and the chromatic number stays $k+1$. The Descartes graph itself has girth at least six: a cycle not confined to a copy uses at least two outer vertices, and two successive outer vertices along such a cycle are separated by at least three edges.

## AI Usage

OpenAI Dot developed the palette-preserving use of repeated Hajós joins and the random matching argument, checked the definitions against the original questions and the earlier nonamenable examples, and drafted this proof. The result uses no computer search or proof assistant.

## AI Reviewers

A separate OpenAI Dot agent checked the scope of Questions 1–2, the known obstruction for each $k\ge4$, the criticality and girth of the edge replacement, and the balanced-coloring union bound for suitable Descartes matchings. The reviewer distinguished arbitrarily large girth in the input from the girth-six guarantee for the output. This was an AI review, not a formal verification.

## References

Brown, Jason I., David Kelly, J. Schönheim, and Robert E. Woodrow. 1990. “Graph Coloring Satisfying Restraints.” *Discrete Mathematics* 80: 123–43. <https://doi.org/10.1016/0012-365X(90)90113-V>.

Descartes, Blanche. 1954. “Solution to Problem 4526.” *American Mathematical Monthly* 61: 352–53. <https://doi.org/10.2307/2307489>.

Erdős, Paul. 1959. “Graph Theory and Probability.” *Canadian Journal of Mathematics* 11: 34–38. <https://users.renyi.hu/~p_erdos/1959-06.pdf>.

Stiebitz, Michael, Thomas Schweser, and Bjarne Toft. 2024. *Brooks’ Theorem: Graph Coloring and Critical Graphs*. Springer. <https://doi.org/10.1007/978-3-031-50065-7>.
