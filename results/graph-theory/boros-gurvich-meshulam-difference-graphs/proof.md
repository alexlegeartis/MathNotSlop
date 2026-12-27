# Original Question

Boros, Gurvich, and Meshulam introduced three models of measured difference graphs (Boros, Gurvich, and Meshulam 2000, 2004). In their minimum model a graph $G$ is $(\min,k)$-realizable if its vertices have set labels $S_x$ such that $$xy\in E(G)\quad\Longleftrightarrow\quad
  \min\{|S_x\setminus S_y|,|S_y\setminus S_x|\}\ge k.$$ The 2000 report singles out the unknown case $k=2$. The later REGS formulation asks: *Is every graph (min,2)-realizable?* (West 2010, Question 2) No common label size is imposed.

# Related Work

Boros, Gurvich, and Meshulam showed that every graph is realizable for some threshold in each of their three models. They obtained logarithmic lower bounds on the required threshold in the maximum and average models, but did not know a graph failing in the minimum model at threshold two (Boros, Gurvich, and Meshulam 2000, 2004). [Balogh and Prince (2009, published online 2010)](https://doi.org/10.1007/s00373-010-0875-3) proved that, for every fixed threshold, almost all sufficiently large graphs have minimum-difference threshold above it. [Füredi and Kantor (2018)](https://doi.org/10.1137/17M1114703) strengthened the quantitative bounds for bipartite graphs. Thus the original threshold-two question was already answered negatively. We retain a self-contained explicit Hadamard-based witness using an ordered six-vertex obstruction; no priority for explicit witnesses is claimed. The fixed-label-size problem is not addressed.



**Theorem 1**. *Let $H$ have vertex set $\{0,1\}^{24}$, with distinct $x,y$ adjacent exactly when $x\cdot y$ is odd. Then its complement is not $(\min,2)$-realizable.*



# An Ordered Obstruction

Suppose sets realize $G$ and put $H=\overline G$. We may assume the sets are finite: for each edge of $G$ retain two witnesses in each directional difference and intersect all the sets with the union of the witnesses. This preserves all edges and cannot create extra ones. Order the vertices by label size, with arbitrary ties. For $a<b$ write $D(a,b)=S_a\setminus S_b$. Its size is the smaller directional difference, so it is at most one on edges of $H$ and at least two on nonedges. For $a<b<c$, $$D(a,c)\subseteq D(a,b)\cup D(b,c).$$ Thus on a forward two-edge path $abc$ with $ac$ a nonedge, the two edge differences are distinct singletons whose union is $D(a,c)$.

Now take an induced square with order $a<b<c<d$, path edges $ab,bc,cd$, and shortcut edge $ad$. Apply the two-path rule to $abc$ and $bcd$. The unique element of $D(b,c)$ belongs to both $D(a,c)$ and $D(b,d)$, so belongs to $S_a\setminus S_d$. Hence $D(b,c)=D(a,d)$, both singletons.

Consider the ordered bipartite graph $F$ on $1<2<3<4<5<6$, with shores $\{1,3,5\}$, $\{2,4,6\}$ and cross-incidence table $$\begin{array}{c|ccc}
 &2&4&6\\\hline
 1&1&1&1\\
 3&1&1&0\\
 5&1&1&1
\end{array}.$$ The induced ordered squares $(2,3,4,5)$, $(1,2,5,6)$, and $(1,4,5,6)$ give $$D(3,4)=D(2,5)=D(1,6)=D(4,5).$$ But $3,4,5$ is a forward two-edge path with nonadjacent endpoints, contradicting distinctness. No such cardinality order can contain $F$ as an ordered induced subgraph.

# An Explicit Graph Forcing Every Order

For the graph $H$ in the theorem put $N=2^{24}$ and $M=2\sqrt N$. The matrix $W_{xy}=(-1)^{x\cdot y}$ satisfies $WW^\top=NI$: for distinct $x,x'$, flipping a bit where they differ pairs the terms of their row inner product with opposite signs. Hence for disjoint sets $A,B$, $$\left|e_H(A,B)-\frac{|A||B|}{2}\right|
  =\frac12|\mathbf{1}_A^\top W\mathbf{1}_B|
  \le \frac{\sqrt N}{2}\sqrt{|A||B|}.$$ If both sets have size at least $M$, then both edge and nonedge densities between them are at least $1/4$.

Take any order of $H$, and divide it into six consecutive blocks, each of size at least $\lfloor N/6\rfloor>N/7$. Choose a representative of $F$ from each block in turn. After $i-1$ choices, restrict each later block to its candidates satisfying the chosen incidences; we maintain candidate sets of size at least $N/(7\cdot4^{i-1})$. For any later candidate set $T$ of size at least $M$, fewer than $M$ vertices in the current set can have fewer than $|T|/4$ incidences of the required kind with $T$; otherwise those $M$ vertices violate the density bound. For $1\le i\le5$, $$\frac{N}{7\cdot4^{i-1}}>M4^{5-i}\ge(6-i)M.$$ Thus the later candidate sets meet the density threshold, and the current set contains a vertex good simultaneously for all $6-i$ later sets. Keep this vertex and restrict each later set to its at least one-quarter fraction of appropriate neighbors or nonneighbors. At the final step the remaining candidate set is nonempty. This embeds $F$ in all orders of $H$, including the cardinality order of any hypothetical representation of its complement.

# AI Usage

An OpenAI research agent derived the ordered-square identity, found the six-vertex obstruction, and constructed the graph that forces it in every ordering. The proof is analytic and uses no computer search or certificate.

# AI Reviewers

A separate OpenAI researcher independently checked the original question, the finite-label reduction, the ordered two-path and square arguments, and the density and greedy embedding bounds for the explicit graph.





Boros, Endre, Vladimir Gurvich, and Roy Meshulam. 2000. “Difference Graphs.” 2000-33. DIMACS. <https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/2000/2000-33.html>.





———. 2004. “Difference Graphs.” *Discrete Mathematics* 276 (1–3): 59–64. <https://doi.org/10.1016/S0012-365X(03)00321-2>.





West, Douglas B. 2010. “Difference Graphs.” Combinatorics REGS 2010 problem archive. <https://dwest.web.illinois.edu/regs/diffgr.html>.






Balogh, József, and Noah Prince. 2009. Minimum difference representations of graphs. *Graphs and Combinatorics* 25(5), 647–655. https://doi.org/10.1007/s00373-010-0875-3.

Füredi, Zoltán, and Ida Kantor. 2018. Kneser ranks of random graphs and minimum difference representations. *SIAM Journal on Discrete Mathematics* 32(2), 1016–1028. https://doi.org/10.1137/17M1114703.
