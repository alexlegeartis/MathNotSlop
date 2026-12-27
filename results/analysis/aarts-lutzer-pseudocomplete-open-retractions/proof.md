::: slopquestion
Do continuous open surjections preserve Oxtoby pseudocompleteness?
:::

A space is weakly $\alpha$-favorable if the second player has a winning full-information strategy in the ordinary Banach--Mazur game of nested nonempty open sets, with nonempty intersection as the winning condition. We prove that a nonempty Tychonoff space $Y$ is weakly $\alpha$-favorable if and only if it is an open continuous image of a Tychonoff pseudocomplete space. Moreover the map can have compact fibers and a continuous section.

# Strategy-tree extension

Fix a winning strategy $\sigma$ on $Y$. Form a rooted tree $T$ of legal finite plays following $\sigma$: a node $p$ records the alternating moves $(U_i,V_i)$, together with an arbitrary positive integer tag on each first-player move. The strategy ignores tags. Write $R_p=V_k$ at depth $k$ and $R_\varnothing=Y$. All are nonempty open sets, nested along descendants. For each nonempty open $W\subset R_p$, there are infinitely many distinct immediate children $q$ of $p$ with $R_q\subset W$, by choosing the next move $W$ and varying its tag.

Let $P$ be the space of nonempty rooted downward-closed chains of $T$, represented by characteristic functions in the compact cube $\{0,1\}^T$. The root, downward closure and comparability conditions are closed finite-coordinate constraints, so $P$ is compact Hausdorff. A finite chain is identified with its last node. Put $C_p=\{b\in P:p\in b\}$, a clopen cylinder. A nonempty basic open set in $P$ has the form $C_p\setminus\bigcup_{j=1}^m C_{q_j}$, because any finite consistent positive demands reduce to their longest node. Its terminal path $p$ belongs to this set; no excluded $q_j$ can be an ancestor of $p$.

Define the Tychonoff subspace $$X=\{(y,b)\in Y\times P:y\in R_p\text{ for each }p\in b\}.$$ Projection $r:X\to Y$ is continuous, and $y\mapsto(y,\varnothing)$ is a continuous section. Each fiber is homeomorphic to the closed subset $P\setminus\bigcup_{p:y\notin R_p}C_p$ of compact $P$. The map is open: a nonempty basic set of $X$ of the form $$H=X\cap\left(U\times(C_p\setminus\bigcup_jC_{q_j})\right)$$ has image exactly $U\cap R_p$, because the finite terminal path $p$ realizes every such point. Empty path parts have empty image.

# Pseudocompleteness

Let $X_p=X\cap(Y\times C_p)$. These are nonempty clopen sets forming a $\pi$-base: for a nonempty basic $H$ above, take an immediate child $q$ with $R_q\subset U\cap R_p$, avoiding the finitely many child branches containing any excluded descendants $q_j$. Then $X_q\subset H$. A centered collection of $X_p$ corresponds to a chain of comparable nodes. If depths are bounded, its longest node gives a common point. Otherwise the chain generates an infinite legal play following $\sigma$, hence some $y$ lies in every response set along the branch $b$; $(y,b)$ belongs to every selected cylinder. Thus every centered subfamily of the clopen $\pi$-base has nonempty intersection. Taking this same base at each stage witnesses pseudocompleteness.

Conversely, an Oxtoby pseudocomplete quasi-regular space has a winning Banach--Mazur strategy: at each move choose an open set with closure contained in the opponent's move, then a member of the corresponding pseudobase inside it. The nested closure condition gives nonempty intersection. Such a winning strategy descends through a continuous open surjection by pulling each opponent's move back inside the preceding response, taking the strategy response there, and projecting it. A common point upstairs maps to a common point below. This proves the characterization.

# The negative answer

Debs [@debs] constructed a completely regular weakly $\alpha$-favorable space with no stationary winning strategy. Galvin and Telgársky [@gt], Corollary 10, prove that a pseudocomplete space has a stationary winning strategy. Therefore Debs's example $Y$ is not pseudocomplete. The above construction expresses it as an open retraction with compact fibers of a pseudocomplete Tychonoff space $X$, resolving the open-image question. The section identifies $Y$ with a closed subspace of $X$ (the singleton terminal root in $P$ is closed). We do not assert the map is closed or perfect. The same question was still stated as open by Leiderman and Tkachenko [@lt]; their result on dense subspaces under additional conditions concerns a different problem.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the strategy-tree lifting construction and located the exact classical topological game results. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the path-space compactness, openness via terminal paths, centered completeness, and the Debs and Galvin--Telgársky implications.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
