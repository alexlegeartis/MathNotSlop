# The questions

For a nondegenerate metric continuum $X$, let $C(X)$ be its hyperspace of nonempty subcontinua with the Hausdorff metric. A minimal closed cover is a closed subset of $C(X)$ consisting of proper nondegenerate subcontinua, whose union is $X$, with no proper closed subfamily still covering $X$ [@Mac95]. Questions 7, 10 and 11 of [@CC00 pp. 116,118] ask, respectively, for the hereditarily locally connected (HLC) continua with only countable such covers; whether a dendrite with countable closed endpoint set can have an arc in such a cover; and which dendrites with closed endpoint set have only totally disconnected such covers. Charatonik [@C00 p. 464] repeats these themes, including the countability characterization in all metric continua.

::: theorem
For a nondegenerate metric continuum $X$, all its minimal closed covers are countable if and only if $X$ is a finite graph. If $X$ is HLC, all its minimal closed covers are totally disconnected if and only if $X$ is a finite graph. More precisely, every HLC non-graph has a minimal closed cover containing an embedded arc.
:::

::: proof
*Proof.* By [@Mac95 Theorem 5], every minimal closed cover of a finite graph is finite; by Theorem 7, if every minimal closed cover is countable, then $X$ is HLC. It remains to prove the stronger last assertion. Assume $X$ is HLC but not a graph. Fitzgerald's characterization [@Fit75 Theorem 4.7] supplies $A\in C(X)$ for which $X\setminus A$ has infinitely many components. Each is open by local connectedness, its closure lies in the component union $A$, and its closure meets $A$ by boundary bumping. If $A$ is a singleton, adjoin the closure of one component to $A$; all remaining components of the complement are unchanged. Thus assume $A$ is nondegenerate and choose distinct components $U_n$.

Their diameters tend to zero: otherwise choose a subsequence and arcs $K_n\subset U_n$ of diameter at least some $\epsilon>0$, possible since connected open subsets of a locally connected continuum are arcwise connected. A Hausdorff-convergent subsequence of $K_n$ has nondegenerate continuum limit $K\subset A$: any point outside $A$ lies in an open component missed by all but at most one $K_n$. The $K_n$ are pairwise disjoint and disjoint from $K$, making $K$ a nondegenerate convergence continuum, forbidden by the HLC characterization [@Nad92 Section 10.4].

Choose $a_n\in\overline{U_n}\cap A$ and a subsequence with $a_n\to a\in A$. Since $A$ is a locally connected continuum, there are subcontinua $P_n\subset A$ containing $a_n,a$ with $\operatorname{diam}P_n\to0$. Choose a nondegenerate arc $J=[a,b]\subset A$ and its terminal closed half $J'$ disjoint from $a$. Choose $c_n\in J'$ such that every point of $J'$ is the limit of a subsequence (for example, concatenate finer finite nets). Set $$B_n=\overline{U_n}\cup P_n\cup[a,c_n],\qquad D=X\setminus\bigcup_{n\ge1}U_n.$$ Here $[a,c_n]$ is the subarc of $J$. The set $D$ is compact and connected, being the union of $A$ and the closures of all unchosen components, each meeting $A$. Every $B_n$ is a continuum; it is proper because it misses $U_m$ for $m\ne n$. Also $A\subset D\subsetneq X$, so $D$ is proper nondegenerate. Therefore $$\mathcal B=\{D\}\cup\{B_n:n\ge1\}\cup\{[a,c]:c\in J'\}$$ consists of proper nondegenerate subcontinua and covers $X$. It is closed in $C(X)$: the map $c\mapsto[a,c]$ is continuous by uniform continuity of an arc parameterization, and $d_H(B_n,[a,c_n])\to0$ since $P_n$ contains $a_n,a$ and both $\operatorname{diam}U_n$ and $\operatorname{diam}P_n$ tend to zero. Thus the only subsequential limits of distinct $B_n$ are the displayed arcs, all of which occur.

By [@Mac95 Theorem 3], choose a minimal closed subcover $\mathcal M\subset\mathcal B$. Any point of $U_n$ belongs only to $B_n$ among the members of $\mathcal B$. Every $B_n$ must belong to $\mathcal M$, and closedness forces every $[a,c]$ with $c\in J'$. The map $c\mapsto[a,c]$ is a continuous injection from a compact arc into the Hausdorff space $C(X)$, hence an embedded arc in $\mathcal M$. ◻
:::

::: corollary
The plane dendrite $$([0,1]\times\{0\})\cup\bigcup_{n\ge2}(\{1/n\}\times[0,1/n])$$ has a minimal closed cover containing an arc. Its endpoint set is countable and closed. A dendrite with closed endpoint set has all minimal closed covers totally disconnected exactly when it is a finite tree.
:::

::: proof
*Proof.* The spikes' diameters tend to zero, so the indicated set is compact and locally connected (including at the origin); horizontal and vertical paths give unique arcs, hence it is a dendrite. Its endpoints are the two trunk endpoints and all spike tips, a convergent sequence plus the right endpoint. It is not a finite graph. Apply the theorem using that dendrites are HLC and finite graphs without circles are finite trees. ◻
:::

# Related work and scope

Macías established the finite-cover characterization and countability's implication of HLC; his Gehman dendrite example refutes the naive HLC converse. The examples in [@CC00] have either countable nonclosed or uncountable closed endpoints. Our construction preserves a compact arc of mandatory limiting cover members for every HLC non-graph. The countable-cover characterization also resolves the related survey question [@C00]. The unrestricted total-disconnectedness classification (Question 8) and its implication to HLC (Question 6) remain outside this result.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the construction, mathematical proof and note.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer checked all three source questions, the convergence continuum argument, and the forced arc and endpoint construction.
