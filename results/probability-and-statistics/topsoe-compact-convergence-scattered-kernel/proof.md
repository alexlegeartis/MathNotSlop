# Statement

The signed New Scottish Book problem 922, dated 10 October 1975 [@topsman manuscript p. 51], is reproduced in [@mauldin p. 319]. Topsøe asks whether probabilities $P_n$ on $\mathbb Q$ may converge weakly to $P$ even though the empty set is the only compact $K$ with $P_n(K)\to P(K)$.

Let $X$ be a countable metric space and $P$ a probability on $X$. Write $A=\{x:P\{x\}>0\}$. Starting with $A^{(0)}=A$, repeatedly remove all relatively isolated points, taking intersections at limit ordinals. This Cantor--Bendixson process stabilizes at a countable ordinal (each nonstationary step removes at least one of countably many points). Let $B$ be the stable crowded kernel and $S=A\setminus B$ the set of removed points. No closedness of $A$ or $B$ in $X$ is assumed.

::: theorem
**Theorem 1**. *$$\inf_{P_n\Rightarrow P}\ \sup\{P(K):K\subset X\text{ compact},                 P_n(K)\to P(K)\}=P(S).$$ In particular compact convergence sets capture arbitrarily near-full mass for every weakly converging sequence with limit $P$ if and only if $A$ is scattered. On $\mathbb Q$ there is a weakly convergent sequence for which no nonempty compact set is a convergence set.*
:::

# Upper bound

If $B$ is empty, the upper bound is immediate. Otherwise keep the subprobability $P|_S$ unchanged and approximate $P|_B$ by finite-support measures $Q_n$ in $B$ having the same mass and pairwise disjoint supports. Enumerate the atoms of $P|_B$; for the first $n$ atoms choose distinct points of $B$ at distance at most $1/n$, avoiding all earlier supports, and assign the corresponding masses. Put the remaining mass at another unused point. Such choices exist because every neighborhood in the crowded metric space $B$ contains infinitely many points. For each bounded continuous function, convergence follows by handling a fixed finite number of atoms first and then bounding the remaining tail. Thus $P_n=P|_S+Q_n\Rightarrow P$.

If compact $K$ meets $B$, the nonempty subset $K\cap B$ of the countable compact metrizable space $K$ has an isolated point $x$ relative to that subset. (Countable compact metric spaces are scattered by the Cantor--Bendixson theorem.) Choose open $U\subset X$ with $K\cap B\cap U=\{x\}$. Pairwise disjoint supports give $Q_n(\{x\})\to0$. The Portmanteau inequality for the compact set $K\setminus U$ and the subprobability weak limit yields $$\limsup_n Q_n(K)\le P|_B(K\setminus U)
      =P|_B(K)-P\{x\}<P|_B(K).$$ Consequently no such $K$ is a convergence set, and every convergence set has $P$-mass at most $P(S)$. On $\mathbb Q$ choose $P$ positive at each rational, so $B=\mathbb Q$ and the upper-bound construction excludes every nonempty compact set.

# Lower bound by a compact saturation tree

Fix any weak sequence $P_n\Rightarrow P$ and a finite set of roots $F\subset S$. Each positive atom $x\in S$ has a rank $\alpha_x$ determined by $x\in A^{(\alpha_x)}\setminus A^{(\alpha_x+1)}$. At each tagged occurrence of a root or child $x$ with positive mass, allocate a positive radius budget $b_x$. Choose an open ball $U_x$ excluding the other points of $A^{(\alpha_x)}$. There are radii $\varepsilon_{n,x}\downarrow0$ with $B(x,\varepsilon_{n,x})\subset U_x$, $\varepsilon_{n,x}\le b_x/4$, and $$P_n(B(x,\varepsilon_{n,x}))\longrightarrow P\{x\}.$$ Indeed, take fixed decreasing $P$-continuity radii and select them along a sufficiently slow diagonal using weak convergence at each fixed radius. Choose a finite set $F_{n,x}$ inside the ball with $P_n(F_{n,x})\ge P_n(B(x,\varepsilon_{n,x}))-1/n$, possible on a countable space.

Include $x$ and create a tagged child for every $y\in F_{n,x}\setminus\{x\}$. Give it budget $b_y\le\min(\varepsilon_{n,x},b_x/4)$. Positive child atoms have strictly smaller rank than $x$; zero-mass children are terminal. Duplicate locations are separate tagged occurrences. This recursion defines a countable, well-founded tree because positive ranks strictly decrease along branches.

Transfinite induction on positive ranks proves each subtree union compact and contained in the closed ball of its root's budget. Indeed, the child subtrees are compact by induction; each lies within $2\varepsilon_{n,x}$ of $x$. For any sequence of points in their union, either infinitely many lie in finitely many child subtrees (giving a convergent subsequence), or their labels $n$ tend to infinity along a subsequence and those points converge to $x$. Terminal subtrees are singletons. The finite union $K$ of root subtree unions is therefore compact.

Every positive atom $x\in K$ has a tagged occurrence, whose finite approximation sets lie in $K$ and carry asymptotically at least $P\{x\}$. For finitely many distinct such $x$, shrinking balls become disjoint, hence summing yields $$\liminf_n P_n(K)\ge\sum_{x\in F'}P\{x\}$$ for each finite $F'\subset K\cap A$. Taking the supremum over $F'$ and applying Portmanteau to $K$ proves mass convergence. Taking finite roots with $P(F)$ arbitrarily close to $P(S)$ proves the lower bound.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the construction, quantitative classification and source screen.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent mathematical review checked the tagged-rank compactness argument, weak convergence and the isolated-point obstruction. The signed manuscript and current solved catalogue were checked; no absolute priority or formal verification is asserted.
