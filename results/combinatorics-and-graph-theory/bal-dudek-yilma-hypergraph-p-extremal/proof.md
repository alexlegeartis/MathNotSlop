> The first Problem 2 in the [REGS 2012 source](https://dwest.web.illinois.edu/regs/pextremal.html) asks whether, for sufficiently large $m$, $f_k(m,p)=f_k(m,1)+g_k(p)$ for some constant $g_k(p)$, and if so for bounds on it. Here $f_k(m,p)$ is the maximum edge count in a simple $k$-uniform hypergraph on $km$ vertices with exactly $p$ perfect matchings.
>
> [Original question](https://dwest.web.illinois.edu/regs/pextremal.html)

# Uniform upper bound and persistence

Let $F_k(m)=f_k(m,1)$. Bal, Dudek and Yilma (Bal, Dudek, and Yilma 2011), Corollary 2.2, give the recurrence $$F_k(m+1)-F_k(m)
 =1+\binom{k(m+1)-1}{k}-\binom{km}{k}.$$ It follows from their forced-block construction, which we reuse for arbitrary prescribed $p$.

Given $H$ with exactly $p$ perfect matchings, fix one matching $M$. As long as another remains, delete an edge of it not in $M$. Each deletion destroys at least one other matching and none creates a matching or destroys $M$. After at most $p-1$ deletions the remaining hypergraph has a unique perfect matching, so $$f_k(m,p)-F_k(m)\le p-1$$ whenever the left side is defined.

To extend $H$ on $km$ vertices, add a fresh block $D$ of size $k$, distinguish $x\in D$, add edge $D$, and all $k$-subsets meeting $D$ but avoiding $x$. Keep all old edges. The only edge containing $x$ is $D$, hence each perfect matching uses $D$ and an old perfect matching. The number of matchings remains $p$, and the added edge count is exactly the recurrence increment. Thus $a_m=f_k(m,p)-F_k(m)$ is nondecreasing once it is defined. This is the known (Bal, Dudek, and Yilma 2011) extension applied to a different matching count.

# An explicit seed

For $p\ge2$ write $q=p-1$, $L=\lfloor\log_2q\rfloor$, $h=L+3$. Construct an acyclic directed graph on $s,t,v_0,\ldots,v_L$ with all arcs $v_i\to t$, $v_i\to v_j$ for $j<i$, and $s\to v_i$ whenever bit $i$ of $q$ is one. There are exactly $2^i$ paths $v_i\to t$, by induction, so exactly $q$ paths from $s$ to $t$. Add the back arc $t\to s$ and all loops. A directed cycle cover either consists of all loops or has a unique non-loop cycle consisting of an $s$--$t$ path followed by the back arc. There are exactly $p$ such covers. Taking the left and right copies of each vertex converts allowed directed arcs into bipartite edges and cycle covers into perfect matchings. This is the directed-cycle interpretation of the binary-expansion seed mechanism in Hartke et al. (Hartke et al. 2013).

For any $k\ge2$ replace every left vertex by its own $(k-1)$-element group, and each edge by that group and the corresponding right vertex. Perfect matchings are still in bijection with the original ones. The simple hypergraph has $kh$ vertices and at least $h+1$ edges (the diagonal edges and at least one additional edge). Consequently $a_h\ge h+1-F_k(h)$. The extension gives all larger admissible orders, while the upper bound limits this nondecreasing integer sequence. Hence it stabilizes, proving $$f_k(m,p)=F_k(m)+g_k(p)\quad(m\text{ sufficiently large}),\qquad
 -\binom{kh}{k}\le g_k(p)\le p-1.$$ In particular the lower bound is $-O_k((\log p)^k)$. For $p=1$ the constant is zero.

# Sharp small counts

On $2k$ vertices, the possible perfect matchings are the $T=\binom{2k}{k}/2$ complementary edge pairs. For $1\le p\le T$, include both edges of exactly $p$ pairs and exactly one edge of each of the others. This gives $p$ perfect matchings and $T+p$ edges, and $F_k(2)=T+1$. The forced extension preserves the excess $p-1$, proving by the upper bound that $f_k(m,p)=F_k(m)+p-1$ for all $m\ge2$ in this range.

# Related Work

The unique-matching theorem and forced-block increment are due to Bal--Dudek--Yilma (Bal, Dudek, and Yilma 2011); the ordinary graph case and stronger bounds for $k=2$ were already handled by Dudek--Schmitt (Dudek and Schmitt 2012) and Hartke et al. (Hartke et al. 2013). Our result answers only the first Problem 2 of the 2011/2012 question page (Bal, Dudek, and Yilma 2012), via their constructions and the deletion bound. We do not resolve the second structural-classification question, determine the eventual constant in general, or improve the known ordinary-graph estimates. Exact-source checks of the contemporary literature, project catalogue and Left to Solve found no exact earlier all-uniformity stabilization answer; no absolute priority claim is made.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot derived the deletion bound, adaptation of the known unique-matching construction, binary-path seed and exact small-p range, and checked the cited primary and related literature. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent root-agent mathematical and source audit passed, including the forced extension recurrence, all-uniformity seed and sharp range.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale (Kravatskiy and Oseledets 2026).

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-bal2011 .csl-entry}
Bal, Deepak, Andrzej Dudek, and Zelealem B. Yilma. 2011. "On the Maximum Number of Edges in a Hypergraph with a Unique Perfect Matching." *Discrete Mathematics* 311: 2577--80. <https://arxiv.org/abs/1104.3158>.
:::

::: {#ref-regs2012 .csl-entry}
---------. 2012. "Hypergraphs with p Perfect Matchings." <https://dwest.web.illinois.edu/regs/pextremal.html>.
:::

::: {#ref-dudek2012 .csl-entry}
Dudek, Andrzej, and John Schmitt. 2012. "On the Size and Structure of Graphs with a Constant Number of 1-Factors." *Discrete Mathematics* 312: 1807--11.
:::

::: {#ref-hartke2013 .csl-entry}
Hartke, Stephen G., Derrick Stolee, Douglas B. West, and Michael Yancey. 2013. "Extremal Graphs with a Given Number of Perfect Matchings." *Journal of Graph Theory*. <https://dwest.web.illinois.edu/pubs/perfmat.pdf>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::
:::
