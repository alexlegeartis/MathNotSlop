# Original question

A decomposition partitions the edges of a host into subgraphs isomorphic to a prescribed graph $H$. At the 2001 British Combinatorial Conference, Keith Edwards asked whether every $\lambda$-partite $H$ decomposes a complete $\lambda$-partite host with all parts of size $n$, for some positive integer $n$ (Cameron 2003, Problem 410). The copies are not required to be induced, and the number of parts of the host is fixed at $\lambda$.

# Related Work

Häggkvist proved the bipartite case (Häggkvist 1989), and Edwards proved the tripartite case (Edwards 2003). Wilson’s theorem concerns complete hosts (Wilson 1975); Lamken and Wilson treat edge-coloured complete hosts (Lamken and Wilson 2000). Bujtás and Tuza study constructions for complete multipartite tiles (Bujtás and Tuza 2016). Keevash’s more general framework includes typical partite designs under divisibility, regularity and extendability hypotheses (Keevash 2018). The argument below starts instead with a finite fractional decomposition and gives an explicit exact lift without asymptotic design machinery.

# Exact lift

For an $r$-uniform hypergraph $G=(V,E)$, let $G[b]$ be its balanced blow-up: replace each vertex by a fiber of $b$ vertices and each edge by all transversals of its fibers. Given a family of permitted tiles (specified subhypergraphs of $G$), a fractional decomposition gives the tiles nonnegative weights summing to one on each base edge.



**Theorem 1**. *Let $r\ge2$ and let $G$ be finite and simple. A fractional decomposition of $G$ by permitted tiles, each having an edge, exists if and only if some $G[b]$ has an exact decomposition into tiles that project isomorphically to permitted tiles.*





*Proof.* The empty host is immediate. Otherwise choose rational weights: the fractional system is rational and bounded, since every tile has an edge. Clearing denominators gives a decomposition of $DG$, in which the $D$ copies of each edge are distinguished. If $D=1$ no blow-up is needed. Otherwise enlarge $D$ to a multiple $q=\prod_{p\mid D}p^{a_p}$ with $a_p\ge |V|$, multiplying the multihypergraph decomposition accordingly. Set $R=\prod_{p\mid D}\mathbf F_{p^{a_p}}$, so $|R|=q$.

Choose elements $z_v\in R$ whose coordinates in each field are linearly independent over its prime field. Then $z_u-z_v$ is a unit whenever $u\ne v$. Also $$\sum_{v\in e}z_v-\sum_{v\in f}z_v$$ is a unit for distinct $e,f\in E$: in each field the coefficients on their symmetric difference are nonzero. Label the $q$ parallel copies of each edge by $R$. For a tile $B$ of the decomposition of $qG$, denote its label on $f$ by $c_{B,f}$, and put $c_{B,f}=0$ when the tile does not use $f$.

Use $R^E$ as each vertex fiber and put $P_f(Z)=\prod_{v\in f}(Z-z_v)$. For each $B$ and each choice of polynomials $S_f$ of degree at most $r-2$ and scalars $t_f\in R$ with $\sum_{f\in E}t_f=0$, lift $v\in V(B)$ to the clone with coordinates $$X_v(f)=S_f(z_v)+t_f P_f(z_v)+c_{B,f}z_v^{r-1} \qquad (f\in E).$$ Keep just the edges of $B$ on these clones.

Consider a physical edge over $e\in E$, whose endpoint vectors $X_v$, for $v\in e$, are given. Interpolation at these $r$ distinct $z_v$ is unique over $R$, since the Vandermonde determinant is a unit. Interpolating $X_v(e)$ with degree at most $r-1$ determines the label $c_{B,e}$ as its coefficient of $Z^{r-1}$, since $P_e$ vanishes there. Thus it determines the unique tile $B$ that uses that labeled edge, as well as $S_e$.

For every $f\ne e$, subtract $c_{B,f}z_v^{r-1}$ and interpolate at these same points. The resulting polynomial is $S_f+t_f(P_f-P_e)$; its coefficient of $Z^{r-1}$ is $$t_f\left(\sum_{v\in e}z_v-\sum_{v\in f}z_v\right).$$ This determines $t_f$ and then $S_f$. The sum constraint determines $t_e$. Conversely the recovered parameters give the prescribed endpoint vectors, so every physical edge belongs to exactly one lifted tile. The fiber size is $b=q^{|E|}$.

For the reverse implication, project the tiles of an exact decomposition of $G[b]$ and give each occurrence weight $b^{-r}$. Exactly $b^r$ physical edges project onto each base edge, so these weights form a fractional decomposition. ◻



# Balanced complete multipartite hosts

Embed $H$ as a subgraph of a balanced complete $\lambda$-partite graph $G$ with sufficiently large parts. The automorphism group of $G$ is transitive on its edges, so the images of $H$ under this group cover every edge the same positive number of times, counting repetitions. Normalizing gives a fractional decomposition. Since $G[b]$ is again balanced complete $\lambda$-partite, the theorem gives the required host. The argument allows disconnected tiles and isolated vertices. The same averaging also applies to an ordinary subhypergraph with an edge in a finite edge-transitive uniform host.

For $\lambda\ge2$ the condition that $H$ has an edge is necessary: no edgeless tile can cover an edge of a positive-size complete multipartite host. A one-part host has no edges and needs no tiles. The result gives some part size, not a spectrum of all admissible sizes.

# AI Usage

OpenAI Dot developed the finite-field interpolation construction, applied symmetry averaging to the original question, and checked the cited design-theoretic literature. No computation is used in the proof.

# AI Reviewers

A separate OpenAI Dot review checked the exact conference formulation, the unit differences in every characteristic, the reconstruction of each lifted tile, the converse, and the treatment of isolated vertices. It also checked the relation to the cited partite design results.





Bujtás, Csilla, and Zsolt Tuza. 2016. “Transversal Designs and Induced Decompositions of Graphs.” *Journal of Combinatorics* 7: 257–69. <https://doi.org/10.4310/JOC.2016.v7.n2.a3>.





Cameron, Peter J. 2003. “Research Problems from the 18th British Combinatorial Conference.” *Discrete Mathematics* 266: 441–51. <https://doi.org/10.1016/S0012-365X(02)00826-9>.





Edwards, Keith. 2003. “Edge Decomposition of Complete Tripartite Graphs.” *Discrete Mathematics* 272: 269–75. <https://doi.org/10.1016/S0012-365X(03)00195-X>.





Häggkvist, Roland. 1989. “Decompositions of Complete Bipartite Graphs.” In *Surveys in Combinatorics, 1989*, edited by J. Siemons, 141:115–47. London Mathematical Society Lecture Note Series. Cambridge University Press.





Keevash, Peter. 2018. “The Existence of Designs II.” <https://arxiv.org/abs/1802.05900>.





Lamken, Esther R., and Richard M. Wilson. 2000. “Decompositions of Edge-Colored Complete Graphs.” *Journal of Combinatorial Theory, Series A* 89: 149–200. <https://doi.org/10.1006/jcta.1999.3005>.





Wilson, Richard M. 1975. “Decompositions of Complete Graphs into Subgraphs Isomorphic to a Given Graph.” In *Proceedings of the Fifth British Combinatorial Conference*, 15:647–59. Congressus Numerantium.




