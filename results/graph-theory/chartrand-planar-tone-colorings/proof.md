# Original Question

In a $t$-tone coloring each vertex receives a set of $t$ colors, and two vertices at distance $d$ must share fewer than $d$ colors. Let $\tau_t(G)$ be the minimum palette size. In the 2011 REGS discussion of Chartrand’s $t$-tone colorings, presented by Kinnersley, Problem 3 asks: *Determine bounds on $\tau_t(G)$ in terms of $\Delta(G)$ when $G$ is planar* (West 2011). The recorded lower and upper exponents were $1/2$ and $1-1/t$. We determine the sharp growth order for every fixed $t$, not the best leading constant.

# Related Work

Cranston, Kim, and Kinnersley proved the square-root order for trees and the exponent $1-1/t$ for graphs of fixed degeneracy (Cranston, Kim, and Kinnersley 2013, Theorems 3.3 and 3.5). Cranston and LaFayette and, later, Bickle obtained sharper planar bounds for $t=2$ (Cranston and LaFayette 2023, Theorem 3.2)(Bickle 2025). Bennett and Nichols determined the leading coefficient on trees (Bennett and Nichols 2025, Theorem 3); Al Bazzal and Togni treat particular outerplanar and Halin classes (Al Bazzal and Togni 2026). We use a weak coloring number of the graph to count pairs at each of the relevant distances. Previous work on powers of sparse graphs also uses weak coloring numbers to control their induced subgraphs (Nešetřil et al. 2020).



**Theorem 1**. *For each fixed $t\ge2$, the ordinary and list $t$-tone chromatic numbers of planar graphs of maximum degree $\Delta\ge1$ are of order $\sqrt\Delta$. One sufficient size for every vertex list is $$p=\left\lceil16t^2\sqrt{W_t\Delta}\right\rceil,\qquad
  W_t=(2t+1)\binom{t+2}{2}.$$ The sharp order also holds on every class of bounded expansion, with a constant depending on the class and $t$.*



# Exact-Distance Pairs

For a vertex order, a vertex $z$ is weakly reachable from $u$ at radius $t$ if it is the least vertex on some path of length at most $t$ starting at $u$. The weak coloring number $\mathrm{wcol}_t(G)$ is the minimum over orders of the largest such reachability count at a vertex. For planar $G$, $\mathrm{wcol}_t(G)\le W_t$ (Heuvel et al. 2017, Theorem 1.6). On any bounded-expansion class each fixed weak coloring number is uniformly bounded (Nešetřil et al. 2020); in this case let $W_t$ denote any class-wide bound.

Fix an order witnessing the bound. For $2\le d\le t$, take a shortest path for each pair at exact distance $d$. Let $z$ be its least vertex. Direct the pair from the endpoint farther from $z$ along the path toward the nearer one, breaking ties arbitrarily. At any tail there are at most $W_t$ possible vertices $z$, and the head belongs to a ball of radius $\lfloor d/2\rfloor$ about $z$. Such a ball has at most $2\Delta^{\lfloor d/2\rfloor}$ vertices for $\Delta\ge2$ by the geometric series bound, and at most two for $\Delta=1$. Hence every induced subgraph of the exact-distance graph has average degree at most $4W_t\Delta^{\lfloor d/2\rfloor}$. Distances here and below are always those of the original graph. At distance one, planar induced subgraphs have average degree at most six; for general bounded expansion, directing each ordinary edge toward its earlier endpoint gives at most $2W_t$ instead.

# Weighted Greedy Coloring

Trim all lists to size $p$. If a vertex at distance $d$ has already received a $t$-set, the probability that a uniformly chosen $t$-subset of our vertex’s list shares $d$ or more colors with it is at most $$\beta_d=\binom td(t/p)^d.$$ Indeed there are at most $\binom td$ specified $d$-sets to avoid, each contained with probability zero or $(t)_d/(p)_d\le(t/p)^d$, where $(t)_d$ is the falling factorial. Give a pair at distance $d\le t$ weight $\beta_d$; larger distances impose no restriction.

Set $x=t^2\sqrt\Delta/p$. Every induced subset has average weighted degree at most $$6t^2/p+4W_t\sum_{d=2}^{t}\frac{x^d}{d!}
   \ \le\ 6t^2/p+2W_t x^2 e^x <1$$ for the stated planar value of $p$: $x\le1/(16\sqrt{W_t})$, so the terms are at most $3/8$ and $1/64$. In general, take $p=\lceil 16t^2(W_t+\sqrt{W_t\Delta})\rceil$; the distance-one term becomes $2W_t t^2/p\le1/8$ and the tail bound is unchanged. We used $\binom td\le t^d/d!$ and $\Delta^{\lfloor d/2\rfloor}\le\Delta^{d/2}$.

Repeatedly delete a vertex of weighted degree less than one in the remaining set. Color in reverse order. At each step the summed probability of a conflict with any already colored vertex is less than one, so an admissible $t$-set exists in the list. This proves the upper bound.

For the lower bound, take a vertex with $\Delta$ neighbors. Their labels avoid its $t$ colors, and each pair of colors is used in at most one neighboring label since any two neighbors are at distance at most two. Thus $\binom{p-t}{2}\ge\Delta\binom t2$, which gives the lower order for any graph. In particular planar stars give examples at every degree. The list bound cannot be smaller than the ordinary one, and edgeless nonempty graphs use exactly $t$.

# AI Usage

An OpenAI research agent derived the exact-distance orientation and the weighted coloring argument, including the list extension and explicit constants. The proof uses no computer search or certificate.

# AI Reviewers

A separate OpenAI researcher independently checked the original problem, the exact-distance orientation, the weighted/list-coloring argument and its constants, the lower bound on stars, and the distinction from prior planar $t=2$ results.





Al Bazzal, Hadeel, and Olivier Togni. 2026. “$t$-Tone Colorings of Outerplanar and Halin Graphs.” arXiv:2603.18674. <https://arxiv.org/abs/2603.18674>.





Bennett, Patrick, and Jade Nichols. 2025. “Some Progress on $t$-Tone Coloring.” arXiv:2510.13382. <https://arxiv.org/abs/2510.13382>.





Bickle, Allan. 2025. “2-Tone Coloring of Planar Graphs.” *Bulletin of the Institute of Combinatorics and Its Applications* 103: 114–29. <https://bica.the-ica.org/Volumes/103/Reprints/BICA2023-46-Reprint.pdf>.





Cranston, Daniel W., Jaehoon Kim, and William B. Kinnersley. 2013. “New Results in $t$-Tone Coloring of Graphs.” *Electronic Journal of Combinatorics* 20 (2): P17. <https://arxiv.org/abs/1108.4751>.





Cranston, Daniel W., and Hudson LaFayette. 2023. “The $t$-Tone Chromatic Number of Classes of Sparse Graphs.” *Australasian Journal of Combinatorics* 86 (3): 458–76. <https://arxiv.org/abs/2212.00610>.





Heuvel, Jan van den, Patrice Ossona de Mendez, Daniel Quiroz, Roman Rabinovich, and Sebastian Siebertz. 2017. “On the Generalised Colouring Numbers of Graphs That Exclude a Fixed Minor.” *European Journal of Combinatorics* 66: 129–44. <https://arxiv.org/abs/1602.09052>.





Nešetřil, Jaroslav, Patrice Ossona de Mendez, Michał Pilipczuk, and Xuding Zhu. 2020. “Clustering Powers of Sparse Graphs.” *Electronic Journal of Combinatorics* 27 (4): P4.17. <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p17/pdf>.





West, Douglas B. 2011. “$t$-Tone Colorings.” Combinatorics REGS problem archive. <https://dwest.web.illinois.edu/regs/ttone.html>.




