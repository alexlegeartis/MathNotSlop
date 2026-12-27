::: slopquestion
Does the edge-cover polynomial of a graph always have at least as many distinct roots as its minimum degree $\delta(G)$?
:::

::: theorem
**Theorem 1**. *A nonempty finite simple graph $G$ of minimum degree $\delta\ge1$ has at least $\delta$ distinct edge-cover polynomial roots other than $-1$. If $\delta\ge2$, at least $2\lceil(\delta-2)/2\rceil$ distinct roots are nonreal.*
:::

::: proof
*Proof.* Let $m$ be its edge count and $E(G,x)=\sum_k e_kx^k$ the enumerator of covering edge subsets. Deleting fewer than $\delta$ edges leaves an edge cover, so $e_{m-k}=\binom mk$ for $0\le k<\delta$ (the coefficient lemma of [@ao]). Equivalently, $P(y)=E(G,y-1)=y^m+O_{\deg}(m-\delta)$, where the remainder is a polynomial of degree at most $m-\delta$. All its first $\delta-1$ coefficients below the leading coefficient vanish. By Newton's identities, for roots $\zeta_i$ with multiplicities, $$\sum_{i=1}^m\zeta_i^k=0,\qquad 1\le k\le\delta-1.$$ Also $1$ is a root of $P$ since $E(G,0)=0$. If there were fewer than $\delta$ distinct nonzero roots $z_1,\ldots,z_s$ with positive multiplicities $w_j$, the equations at $k=1,\ldots,s$ would give $Vw=0$ for the invertible shifted Vandermonde matrix $V_{kj}=z_j^k$. This contradicts positive multiplicities. Shifting back proves the first assertion. For the second, enumerate the distinct nonreal roots in conjugate pairs $z_j,\bar z_j$, $1\le j\le h$. Suppose $2h+2\le\delta-1$. The polynomial $$Q(y)=y^2\prod_{j=1}^h(y-z_j)(y-\bar z_j)$$ has degree $2h+2$ and zero constant term, so by linearity of the vanishing Newton sums $\sum_i Q(\zeta_i)=0$. But $Q$ vanishes on the nonreal roots, is nonnegative on the real axis, and is strictly positive at the root 1. Contradiction. Thus $2h+2\ge\delta$, yielding the stated bound after rounding to an even integer. ◻
:::

When $\delta=0$, a graph with an isolated vertex has zero polynomial and the minimum-degree statement is vacuous. Akbari and Oboudi's earlier Theorem 16 [@ao] proved a nonreal-root bound with multiplicities; our second assertion counts distinct roots. Other edge-cover root conjectures in Alikhani's paper are not claimed here.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the shifted Newton--Vandermonde argument and positive test polynomial. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked original Conjecture 5, known coefficient lemma, real conjugate pairs and distinct-root bounds.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
