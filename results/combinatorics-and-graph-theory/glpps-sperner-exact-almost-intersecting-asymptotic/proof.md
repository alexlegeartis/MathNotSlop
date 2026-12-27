::: slopquestion
Immediately before Construction 3.15, the authors ask about the largest Sperner $2$-almost intersecting (and more generally $\ell$-almost intersecting) family: *Is the following construction optimal or asymptotically optimal?* Their proposed construction has leading coefficient $(\ell+1)/2^{\ell+1}$ relative to the central binomial coefficient. See [the April 2010 manuscript, p. 10, §3](https://www.renyi.hu/~gerbner/papers/glpps2.pdf#page=10).
:::

# Statement and upper bound

Write $b_n=\binom n{\lfloor n/2\rfloor}$ and let $m_\ell(n)$ denote the maximum size in the question, with $\ell\ge2$ fixed. We prove $$\lim_{n\to\infty}\frac{m_\ell(n)}{b_n}=\frac12.$$ Thus the coefficient $(\ell+1)/2^{\ell+1}<1/2$ of Construction 3.15 is not optimal even asymptotically. The assertion concerns an exact disjointness degree, not merely an upper bound on the degree.

Let $\mathcal F$ be a Sperner exactly $\ell$-almost intersecting family, and $\overline{\mathcal F}=\{[n]\setminus A:A\in\mathcal F\}$. No complementary pair belongs to $\mathcal F$: a further disjoint neighbor of a member of such a pair would be a proper subset of the other member, contrary to the Sperner property. Also no $A,B\in\mathcal F$ satisfy $A\cup B=[n]$, because any disjoint neighbor $C$ of $B$ satisfies $C\subseteq B^c\subseteq A$. The Sperner property forces $C=A=B^c$, which we have just ruled out.

Let $\mathcal F'$ consist of the members of $\mathcal F$ of sizes in $[n/3,2n/3]$. A uniform maximal chain meets $\mathcal F'$ with probability $$p=\sum_{A\in\mathcal F'}\binom n{|A|}^{-1}.$$ It meets $\overline{\mathcal F'}$ with the same probability. If it meets both, the unique members $A\in\mathcal F'$ and $B^c\in\overline{\mathcal F'}$ on it satisfy $A\subsetneq B^c$: equality would be a complementary pair, and reverse inclusion would give a full union. For a fixed $A$, at most $\ell$ such $B$ exist, and conditional on including $A$ the chance of including a given such $B^c$ is $$\binom{n-|A|}{|B|}^{-1}\le\frac3n .$$ Here strict inclusion and the central size range ensure $1\le |B|\le n-|A|-1$. Therefore the intersection of the hitting events has probability at most $3\ell p/n\le3\ell/n$. Their union has probability at most one, so $p\le1/2+3\ell/(2n)$. This gives $$|\mathcal F'|\le\left(\frac12+\frac{3\ell}{2n}\right)b_n.$$ The remaining subsets number $O(2^n/n)=o(b_n)$ by Chebyshev's inequality for $\operatorname{Bin}(n,1/2)$ and the central binomial estimate. The claimed upper limit follows.

# An exact-degree pattern

Fix a finite set $T$. Suppose $\mathcal S\subset 2^T$ and its complement image $\mathcal S'=\{T\setminus P:P\in\mathcal S\}$ are disjoint, and every $P\in\mathcal S$ has exactly $\ell$ one-element extensions in $\mathcal S'$. Complementation gives exactly $\ell$ one-element deletions from every member of $\mathcal S'$ into $\mathcal S$.

Take $T$ to consist of $r$ ordered blocks, each of size $2\ell-1$. A block is active when its intersection with the pattern has size $\ell-1$ or $\ell$. Let $\mathcal S_r$ comprise the patterns whose first active block exists and has size $\ell-1$. Its complement image comprises those whose first active block has size $\ell$. These classes partition the patterns except for those with no active block. With $$\beta_\ell=2^{-(2\ell-1)}\binom{2\ell-1}{\ell-1}$$ we have $$\frac{|\mathcal S_r|}{2^{|T|}}
 =\frac{1-(1-2\beta_\ell)^r}{2}.$$ Adding a coordinate in an earlier inactive block can at most make it lower active, while adding one in a later block does not change the first active block. Adding any of the $\ell$ unused coordinates in the first lower active block makes that block upper active. Hence precisely $\ell$ extensions of each pattern in $\mathcal S_r$ lie in $\mathcal S'_r$.

# Lifting the pattern to both parities

For odd $n=2k+1$ take all $k$-sets $A$ with $A\cap T\in\mathcal S_r$. The family is Sperner. Every disjoint $k$-set to $A$ has the form $[n]\setminus(A\cup\{x\})$, with unique $x\notin A$. If $x\notin T$ its pattern is in $\mathcal S'_r$ and it is not selected. Otherwise its pattern is in $\mathcal S_r$ exactly when the one-element extension of $A\cap T$ by $x$ is in $\mathcal S'_r$. This gives exactly $\ell$ disjoint members.

For even $n=2k+2$ choose $z\notin T$ and write $U=[n]\setminus\{z\}$. Let $\mathcal L$ comprise the $(k-1)$-sets of $U$ with patterns in $\mathcal S_r$, and let $\mathcal H$ comprise the $k$-sets of $U$ with patterns in $\mathcal S'_r$. Each member of $\mathcal L$ is contained in exactly $\ell$ members of $\mathcal H$, and each member of $\mathcal H$ contains exactly $\ell$ members of $\mathcal L$. Define $$\mathcal F=\{L\cup\{z\}:L\in\mathcal L\}
 \ \cup\ \{U\setminus H:H\in\mathcal H\}.$$ The first class has size-$k$ members containing $z$, and the second has size-$(k+1)$ members avoiding $z$. Thus neither class contains comparable pairs, and neither can contain a member of the other. Each class is internally intersecting (the first at $z$, the second by cardinality). Members from opposite classes are disjoint exactly when $L\subseteq H$. This establishes the exact degree condition also for even $n$.

For fixed $r$ every fixed pattern on $T$ has asymptotic probability $2^{-|T|}$ on a uniform central-size subset. In the even construction the sum of the two unconditioned layer sizes is $\binom{2k+1}{k-1}+\binom{2k+1}{k}=\binom{2k+2}{k}\sim b_n$. Thus both constructions have asymptotic size $$\frac{1-(1-2\beta_\ell)^r}{2}\,b_n.$$ Taking the lower limit in $n$ first, then letting the fixed block count $r$ tend to infinity proves the lower limit $1/2$. This completes the asymptotic determination.

# Related Work

The original Construction 3.15 and its preceding problem are in (Gerbner et al. 2012). Their surrounding results for unrestricted families, and the separate Conjecture 1.2, are not the subject of this proof. Lehner and Verret (Lehner and Verret 2020), §2, use the odd graph in a different maximum-degree-one question, while Gerbner and Patkós (Gerbner and Patkós 2024) study forbidden-subgraph conditions in the Kneser cube without our simultaneous Sperner and exact-degree conditions. We do not determine the exact finite maximum. We found no exact prior for the stated asymptotic in the targeted literature, MathNotSlop catalogue and official Left to Solve and VibeMathed screening; this is not an absolute priority claim.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot independently developed the random-chain upper bound and the first-active-block constructions for both parities, identified the exact source question, and screened prior work. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent root-agent mathematical and primary-source audit passed, checking the complement/full-union exclusion, chain probability, exact extension/deletion degrees, both parity lifts and ordered limiting argument. No human peer review or Lean formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-glpps2012 .csl-entry}
Gerbner, Dániel, Nathan Lemons, Cory Palmer, Balázs Patkós, and Vajk Szécsi. 2012. "Almost Intersecting Families of Sets." *SIAM Journal on Discrete Mathematics* 26 (4): 1657--69. <https://doi.org/10.1137/120878744>.
:::

::: {#ref-gerbner2024 .csl-entry}
Gerbner, Dániel, and Balázs Patkós. 2024. "A Note on Vertex Turán Problems in the Kneser Cube." <https://arxiv.org/abs/2402.02525>.
:::

::: {#ref-lehner2020 .csl-entry}
Lehner, Florian, and Gabriel Verret. 2020. "Counterexamples to \"a Conjecture on Induced Subgraphs of Cayley Graphs\"." <https://arxiv.org/abs/2004.01327>.
:::
:::
