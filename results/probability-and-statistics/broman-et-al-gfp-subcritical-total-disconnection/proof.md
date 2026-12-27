::: slopquestion
For generalized fractal percolation, does $\mathbb P(Y(N,d)\le pN^d)\to1$ for some $p<p_c(d)$ imply that the crossing probability tends to zero as $N\to\infty$?
:::

Fix $d\ge2$. Each retained parent cube has $N^d$ children, of which $Y=Y(N,d)$ are selected uniformly, independently at every parent and depth. Write $D_Y$ for the nested closed limit. The site graph $L^d$ of [@bvc] joins distinct lattice indices with sup-distance at most one and at least one equal coordinate (cube contact other than a singleton corner). Its iid site threshold is $p_c(d)$.

::: theorem
**Theorem 1**. *If $\mathbb P(Y\le pN^d)\to1$ for a fixed $p<p_c(d)$, then for all sufficiently large $N$ the limit $D_Y$ is almost surely totally disconnected.*
:::

# Corner avoidance

Let $r=\mathbb EY/N^d$. Use independent potential draws and uniform permutations at all parent cubes, even unretained ones, selecting the first $Y$ children. For each cube $C$, let $F_C$ denote its closed descendant limit if genealogically retained and the empty set otherwise. At each fixed depth, $D_Y$ is the finite union of the $F_C$: intersections commute with finite unions of separately nested compact sets. For fixed $r<1$, any particular corner of a retained cube has a unique successor child containing that corner, and then a unique corner descendant at each level. Survival probability through $l$ levels is $r^l\to0$. A countable union bound eliminates all corners from their own descendant pieces almost surely. Therefore intersecting distinct pieces at the same depth have $L^d$-adjacent indices. For a nonempty compact connected $K\subset D_Y$, the finite family of nonempty compact sets $K\cap F_C$ covers $K$ and has connected intersection graph (otherwise a partition gives a separation). Thus its index set is $L^d$-connected. If $K$ has sup-diameter at least $\delta$, depth $k$ indices span coordinate distance at least $\delta N^k-1$.

# Coupling with subcritical sites

Choose $p<q<p_c(d)$ and put $\epsilon_N=\mathbb P(Y>pN^d)$. Since $r\le p+(1-p)\epsilon_N<1$ eventually, corner avoidance holds. Independently at each parent sample $B\sim\operatorname{Bin}(N^d,q)$ and use the same uniform permutation to choose the first $B$ comparison children. They form iid Bernoulli($q$) sites, globally independent across parents; their law follows by conditioning on the binomial count. Except for an event of probability at most $$b_N=\epsilon_N+\exp(-2(q-p)^2N^d),$$ the true set is contained in the comparison set, by Hoeffding's inequality. Subcritical site clusters on the locally finite transitive graph $L^d$ have exponentially decaying size: $\mathbb P_q(|C(x)|\ge l)\le e^{-cl}$, with $c>0$ depending on $q,d$ [@av]. Already at the first generation, a crossing would imply a connected sequence of descendant pieces from leftmost to rightmost layer. Thus its probability is at most $b_N+N^{d-1}e^{-cN}\to0$, proving the original question.

# Finite-range patches

We strengthen this to eventual absence of every nontrivial component. At a fixed depth $n$, put $M=N^n$. For parent index $i$ let $Q_i$ be the union of available parents within sup-index distance one. Call $G_i$ the event that the selected child slots within this patch (using potential draws regardless of ancestor retention) contain an $L^d$-connected cluster of absolute child-index diameter at least $N$. The patch contains at most $3^d$ parents. The coupling and exponential cluster tail give $$\mathbb P(G_i)\le\eta_N:=3^d b_N+(3N)^d e^{-cN}\longrightarrow0.$$ The union bound over child slots uses the fact that a cluster of coordinate diameter $N$ has at least $N+1$ vertices. Patch events for distinct parent indices congruent modulo 3 in every coordinate are independent because they use disjoint potential arrays. No conditioning on ancestor retention is needed. Suppose a compact connected $K\subset D_Y$ has diameter at least $\delta>0$ and $3/M<\delta$. For every parent $i$ meeting $K$ in its descendant piece, pick a retained child inside $i$ whose descendant piece meets $K$. Since the patch has physical diameter at most $3/M$, there is also a child outside it meeting $K$. The connected graph of intersecting child descendant pieces contains a path from the starting child to the outside child. Stop at its first departure. If the departing parent has coordinate $i_l+2$ (respectively $i_l-2$), the preceding child has absolute coordinate $N(i_l+2)-1$ (respectively $N(i_l-1)$), at distance at least $N$ from the starting child's coordinate in $i$. The prefix is a connected chain of child slots inside $Q_i$. Thus every parent of $K$ satisfies $G_i$. Moreover the parent index graph contains a simple path with $\ell=\lfloor\delta M/2\rfloor$ distinct vertices for large $M$. Count such paths in the full sup-nearest-neighbor graph of degree $D=3^d-1$. There are at most $M^d D^{\ell-1}$, and for each at least $\ell/3^d$ vertices fall in a single residue class modulo 3. Their patch events are independent, so the probability of any all-$G$ path is at most $$M^dD^{\ell-1}\eta_N^{\ell/3^d}.$$ If $N$ is large enough that $\eta_N<D^{-3^d}$, this tends to zero as $n\to\infty$ at fixed $N$. Existence of such a connected $K$ implies an all-$G$ path at every sufficiently large depth, so the probability of such existence is zero (or use outer probability to avoid set-event measurability). Intersecting over $\delta=1,1/2,\ldots$, all components of the compact limit are singletons. This proves the theorem.

# Scope

The argument handles rare completely full parents without demanding global stochastic domination. It concerns the homogeneous GFP model with independent potential parent arrays and uniform subsets conditional on their count. It does not answer the distinct fat-percolation dust problem.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the exchangeable prefix comparison, compact-component corner reduction and independent patch argument. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source lattice threshold, corner survival, finite-cover connectivity, patch departure and residue-class path bound.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
