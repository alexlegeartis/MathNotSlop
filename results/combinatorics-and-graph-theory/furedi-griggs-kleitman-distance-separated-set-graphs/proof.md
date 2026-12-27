::: slopquestion
Conjecture 5.3. Let $t,d,k\in\mathbb Z^+$. Then $\chi(G_t(d(k-1)+2t-1,d))\ge k$.
:::

# Proof

The graph $G_t(n,d)$ is the graph on the $t$-element subsets of $[n]=\{1,\ldots,n\}$; two vertices $A,B$ are adjacent if $\min_{a\in A,b\in B}|a-b|\ge d$. There is no separation requirement within a single set. We will prove the exact formula $$\chi(G_t(n,d))=
\begin{cases}
0,&n<t,\\
1,&t\le n<2t+d-1,\\
1+\lfloor(n-2t+1)/d\rfloor,&n\ge 2t+d-1.
\end{cases}$$ The first case uses the empty-graph convention.

#### Lower bound at the threshold.

Fix $k\ge2$ and let $N=d(k-1)+2t-1$. Consider the antipodal polyhedral sphere $$X=\left\{x\in\mathbb R^k:\ \sum_i x_i=0,\ \sum_i|x_i|=2\right\},$$ equivariantly homeomorphic by radial normalization to $S^{k-2}$. The positive coordinates sum to $1$, and the absolute values of the negative coordinates also sum to $1$.

Choose $1/2<\varepsilon<1$ and define $$\ell_i=1+(t-\varepsilon)|x_i|,\qquad
s_i=\sum_{j<i}(\ell_j+d-1),\qquad
J_i=(s_i,s_i+\ell_i).$$ These $k$ disjoint open intervals, in that order, have intervening gaps $d-1$. Their endpoints vary continuously on $X$ and are unchanged under $x\mapsto-x$. All lie in $(0,L)$, where $$L=\sum_i\ell_i+(k-1)(d-1)
=N+2-2\varepsilon\in(N,N+1).$$ Consequently the integer sites in the intervals belong to $[N]$.

Write $U_+(x)=\bigcup_{x_i>0}J_i$ and $U_-(x)=\bigcup_{x_i<0}J_i$. An open interval of length $\ell$ contains at least $\ell-1$ integers: explicitly the count in $(a,b)$ is $\lceil b\rceil-\lfloor a\rfloor-1$. Therefore each of $U_+(x)$ and $U_-(x)$ contains at least $t-\varepsilon>t-1$ integer sites and hence at least $t$. Any positive site and negative site belong to distinct open intervals, so their distance exceeds $d-1$ and, being integer, is at least $d$.

Suppose that $G_t(N,d)$ has a proper coloring with at most $k-1$ colors. For each color $c$ let $O_c$ consist of all $x\in X$ for which there exists a $t$-subset of color $c$ entirely contained in $U_+(x)$. Each $O_c$ is open: for any particular witness and assignment of its sites to intervals, the inequalities asserting positive signs and strict containment persist under sufficiently small perturbations. These sets cover $X$ by the integer count. No $O_c$ contains an antipodal pair: a witness at $x$ and one at $-x$ would have the same color and lie in the two opposite-sign unions, making them adjacent by the distance condition.

The Lusternik--Schnirelmann cover formulation of the Borsuk--Ulam theorem says that a sphere $S^m$ cannot be covered by $m+1$ relatively open sets all avoiding antipodal pairs (see [@matousek]). For completeness, continuous nonnegative functions subordinate to such a cover, normalized to sum to $1$, have antipodal differences giving an odd map into the $m$-dimensional sum-zero hyperplane. This map never vanishes because one function is positive at each point and zero at its antipode, contradicting Borsuk--Ulam. For $m=0$ the assertion is immediate. Applied with $m=k-2$, this proves the required lower bound $\chi(G_t(N,d))\ge k$. The case $k=1$ of the conjecture is immediate from nonemptiness.

#### Upper bound and general orders.

An edge needs $2t$ distinct sites whose ordered union has at least one pair of consecutive opposite-set sites, with at least $d-1$ intervening unused integers. Thus a graph of this kind on fewer than $2t+d-1$ sites has no edges.

Now let $n\ge2t+d-1$ and set $k=1+\lfloor(n-2t+1)/d\rfloor$. The graph contains the threshold graph on the first $N=d(k-1)+2t-1$ sites, hence has chromatic number at least $k$. For the reverse inequality, as in Proposition 2.2 of [@fgk], partition the first $(k-1)d$ sites into $k-1$ consecutive blocks of length $d$. Color every $t$-set with least element in such a block by the index of the block. Sets assigned the same block cannot be adjacent, because their least elements differ by less than $d$. Give all remaining sets the last color. Their sites lie in a tail of length between $2t-1$ and $2t+d-2$, which admits no edge by the preceding observation. This proves the formula.

#### Labellings.

A distance-$d$ $t$-labelling with labels in $[n]$ is exactly a homomorphism to $G_t(n,d)$. Accordingly, among graphs of chromatic number $k\ge2$ the smallest attainable label budget is precisely $d(k-1)+2t-1$; the threshold graph attains it. This establishes the sharp lower endpoint of the range in the original Theorem 5.1. For a nonempty graph of chromatic number one the budget is $t$.

# Relation to prior work

The cases $d=1$ (the classical Kneser chromatic number theorem of Lovász [@lovasz], with Bárány's shorter proof [@barany]) and $t=2$ (Theorem 2.1 of [@fgk]) are known. The upper bound and the $t=1$ case are likewise known. The present construction gives the general lower bound using the topological route suggested by the authors. Their stronger, separately stated Conjecture 5.2 on the existence of graphs attaining *every* value between the two extremal $t$-labelling budgets does not follow from the argument and is not claimed.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent checked the original manuscript, discovered the antipodal construction by assigning a base unit of length to every moving interval, and derived the proof. The agent also screened the current SLOP catalog, full Left to Solve and VibeMathed exports, Evidence Press releases and targeted mathematical literature. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the interval and integer-site counts, strict separation and open-cover continuity, Borsuk--Ulam contradiction, endpoint cases and matching upper bound, against the historical source. No human peer review or machine proof verification is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
