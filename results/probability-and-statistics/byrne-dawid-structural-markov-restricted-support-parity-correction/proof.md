# Restricted-support counterexamples for structural Markov graph laws (2014)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

Byrne and Dawid defined the clique exponential family on an arbitrary fixed support of decomposable graphs and conjectured that structural meta-Markov supports suffice for their characterization of structural Markov laws. Li subsequently claimed refutations for undirected graphs and for Markov equivalence classes of directed acyclic graphs, together with positive sufficient support conditions. His displayed counterexamples concern positivity outside the indicated supports. We give explicit six-element support families in each model for which a strictly positive structural Markov law is not exponential even when normalized on that very support. In both examples an even--odd product identity is the sole exponential-family constraint. A real linear rank criterion gives the exact fixed-support condition for equivalence of the two properties.

## Fixed-support formulation

In [Byrne–Dawid (2014/2015), Section 6.1](https://arxiv.org/abs/1403.5689v4), first posed in the November 2014 preprint, Byrne and Dawid conjecture that structural meta-Markov supports can replace full support in their Theorems 3.15 and 5.10. Li [Li (2020/2022)](https://files.sciengine.com/pdfs/1674-7216/A4791A37C2D94465A1D9696C8B380147.pdf) claimed negative answers to both conjectures and gave sufficient support conditions. Here we address a precise issue in the negative examples: the exponential family in Definition 3.6 of [Byrne–Dawid (2014/2015)](https://arxiv.org/abs/1403.5689v4) is defined on a prescribed family of graphs, not by requiring its support to arise as the set of positive probabilities of a distribution on the entire graph space.

Let $F$ be a nonempty finite support. For either statistic $t$ below, the restricted exponential family consists of
$$
 p_\omega(G)=\frac{\exp(\omega\cdot t(G))}
 {\sum_{H\in F}\exp(\omega\cdot t(H))},\quad G\in F,
 \qquad \omega\in\mathbb R^{2^{|V|}},
 \tag{1}
$$
and zero mass outside $F$.

For undirected decomposable graphs on a fixed vertex set $V$, a decomposition $(A,B)$ means $A\cup B=V$, the separator $A\cap B$ is complete (possibly empty), and no edge joins $A\setminus B$ to $B\setminus A$. A graph law is structurally Markov if, conditional on any decomposition event of positive probability, the induced graphs on $A$ and $B$ are independent. The support is structurally meta-Markov if the possible pairs of induced graphs at every nonempty decomposition event form a Cartesian product. The clique vector $t(G)$ is the Möbius inverse of the completeness indicators $c_S(G)=\mathbf1_{\{G_S\text{ complete}\}}$, over subsets $S$ of $V$; equivalently, it is the sum of unit vectors at maximal cliques minus the sum of unit vectors at their separators, counted with multiplicity [Byrne–Dawid (2014/2015), Definitions 3.1–3.6 and Theorem 3.13](https://arxiv.org/abs/1403.5689v4).

For a directed acyclic graph (DAG), an ancestral set contains every parent of its vertices. A dagoid is a Markov equivalence class of DAGs and an ancestral set in a dagoid is ancestral in some representative. For an ancestral set $A$, the two projections of a dagoid $D$ are the induced dagoid $D_A$ and the remainder $D_{V\mid A}$, obtained by completing the DAG on $A$ in an acyclic order while leaving every other arrow unchanged. These are well-defined and reconstruct the dagoid by ancestral insertion [Byrne–Dawid (2014/2015), Definitions 5.2–5.4 and Theorem 5.3](https://arxiv.org/abs/1403.5689v4). Structural Markov and meta-Markov properties are defined by conditional independence and Cartesian-product support of these projections at each nonempty ancestral-set event, respectively. The d-clique vector is
$$
 t(D)=\delta(\varnothing)+
 \sum_{v\in V}\left[\delta(\operatorname{pa}(v)\cup\{v\})
             -\delta(\operatorname{pa}(v))\right],
$$
where $\delta(S)$ is the unit vector with coordinate indexed by $S\subseteq V$ and $\operatorname{pa}(v)$ denotes the parent set in a representative. This is independent of the representative and identifies the dagoid [Byrne–Dawid (2014/2015), Definition 5.6 and Theorem 5.8](https://arxiv.org/abs/1403.5689v4). In both models, $\sum_{S\subseteq V}t_S(G)=1$.

We use the following elementary observation. If a family of ordered pairs has the property that any two agree in at least one coordinate, then one coordinate is constant throughout the family. Indeed, if two first coordinates differ, their second coordinates must coincide; the second coordinate of every other pair must agree with this common value. If no first coordinates differ, the first is constant.

## Undirected counterexample

**Theorem.**
There is a structurally meta-Markov support consisting of six decomposable graphs on six vertices, and a strictly positive structurally Markov law on it that does not belong to (1).


Take disjoint triples $\{u_1,u_2,u_3\}$ and $\{v_1,v_2,v_3\}$. For each permutation $\sigma$ of $\{1,2,3\}$ let $G_\sigma$ consist exactly of the three matching edges $\{u_i,v_{\sigma(i)}\}$. The six graphs form our support $F$.

Consider a decomposition $(A,B)$ shared by two distinct matchings $G_\sigma,G_\tau$. Their symmetric difference is a single alternating cycle $C$ of length four or six, because the relative permutation has one nontrivial cycle. A common complete separator $S=A\cap B$ has at most two vertices, and if it has two they form a common matching edge outside $C$. Deleting $S$ from $C$ therefore leaves a nonempty connected graph. Since no edge of either matching joins $A\setminus B$ to $B\setminus A$, the vertices of $C\setminus S$ are all on one side. Each changing edge belongs to $C$, so the induced graphs on the other side coincide.

By the observation above, at every nonempty decomposition event one projection is constant on the entire support of that event. This proves both the meta-Markov property and the structural Markov property for every positive law on $F$.

For these graphs, the maximal cliques are the three matching edges, and their separators are two copies of the empty set. Thus
$$
 t(G_\sigma)=\sum_{i=1}^3\delta(\{u_i,v_{\sigma(i)}\})-2\delta(\varnothing).
$$
Each of the nine possible edges occurs once among even permutations and once among odd permutations. Consequently
$$
 \sum_{\sigma\ {\mathrm{even}}} t(G_\sigma)=\sum_{\sigma\ {\mathrm{odd}}} t(G_\sigma).
 \tag{2}
$$
Any distribution of the form (1) must satisfy
$$
 \prod_{\sigma\ {\mathrm{even}}}p(G_\sigma)
 =\prod_{\sigma\ {\mathrm{odd}}}p(G_\sigma). \tag{3}
$$
Assigning probability $2/7$ to the identity matching and $1/7$ to each of the other five violates (3). This proves the theorem.

In fact (3) is the only restriction on positive exponential laws on $F$. If $\sum_\sigma a_\sigma t(G_\sigma)=0$, then every edge coordinate gives $a_\sigma+a_\tau=0$ for the even and odd matchings containing that edge. Every even/odd pair of permutations differs by a transposition and shares exactly one edge. Thus all even coefficients equal some constant and all odd coefficients its negative. Relation (2) spans the kernel, and the six statistic vectors have rank five. The log of a positive probability vector belongs to their parameter image exactly when (3) holds; the constant vector belongs to that image by the coordinate-sum identity. This proves the stated characterization.

## Directed counterexample

**Theorem.**
There is a structurally meta-Markov support of six dagoids on seven vertices, all represented by unique DAGs, with a strictly positive structurally Markov law outside the restricted d-clique exponential family.


Let $V=\{a,b,c,d,1,2,3\}$, with the first four vertices sources. For each permutation $(x,z,y)$ of $(1,2,3)$ define the DAG by
$$
 \operatorname{pa}(x)=\{a,b\},\qquad
 \operatorname{pa}(z)=\{c,x\},\qquad
 \operatorname{pa}(y)=\{d,x,z\}.
$$
It is acyclic, with internal order $x,z,y$. Every arrow belongs to an unshielded collider: $a\to x\leftarrow b$, $c\to z\leftarrow x$, and $d\to y\leftarrow x$ or $d\to y\leftarrow z$. In each collider the two parents are nonadjacent. By the characterization of Markov equivalence by skeleton and unshielded colliders [Byrne–Dawid (2014/2015), Theorem A.1](https://arxiv.org/abs/1403.5689v4), every arrow is forced in its equivalence class. Each of the six distinct DAGs thus represents a singleton dagoid $D_{xzy}$.

The internal vertices form a transitive tournament. Ancestral sets meet them in a prefix of their internal order. Consider two members with a common ancestral set $A$.

- If $A$ contains no internal vertex, both induced graphs are empty on their source vertices.
- If $A$ contains one internal vertex, that vertex occupies the first role $x$ in both members, and the only internal arrows of $A$ are $a\to x$ and $b\to x$. The induced graphs coincide.
- If $A$ contains two internal vertices, these occupy the first two roles, and the last vertex $y$ is fixed. Ancestry forces $a,b,c\in A$. The arrows not internal to $A$ are precisely $d\to y$ and the two arrows from the unordered pair $\{x,z\}$ to $y$, in both members. Completing $A$ in a common order therefore gives the same remainder.
- If $A$ contains all three internal vertices, it is all of $V$, and both remainders are the complete dagoid.

The pair-coordinate observation proves that one projection is constant on every ancestral-set event. The support is meta-Markov and every positive law on it is structurally Markov.

Writing $C=\delta(\varnothing)+\sum_{s\in\{a,b,c,d\}}(\delta(\{s\})-\delta(\varnothing))$, the d-clique vector is
$$
\begin{split}
 t(D_{xzy})={}&C+\delta(\{a,b,x\})-\delta(\{a,b\})\\
 &+\delta(\{c,x,z\})-\delta(\{c,x\})\\
 &+\delta(\{d,1,2,3\})-\delta(\{d,x,z\}).
\end{split}
$$
Each first vertex and each unordered pair of first two vertices occurs once in each parity class of the six permutations. Thus the even and odd sums of statistic vectors agree. Every restricted exponential law obeys the product identity (3), now with the dagoids indexed by permutations. Probability $2/7$ at $D_{123}$ and $1/7$ at each other member violates it.

Again this is the only constraint. In a linear relation, the coordinate $\{a,b,x\}$ forces zero sum of coefficients with first role $x$, and the coordinate $\{c,x,z\}$ forces zero sum for each unordered first pair, equivalently each last role $y$. These coordinates occur nowhere else in the formula. Identifying the six permutations with the pairs $(x,y)$ for $x\ne y$ gives the six edges of a single bipartite cycle, namely the complete $3$-by-$3$ bipartite graph with its diagonal matching removed. The zero-sum conditions at both endpoints force alternating coefficients around the cycle. Consecutive permutations have opposite parity, so this is precisely the one-dimensional parity relation. As in the undirected case the statistic rank is five and (3) characterizes the restricted exponential laws.

## Exact rank condition

For a fixed finite nonempty family $F$ in either model, let $T$ be the matrix whose row indexed by $G\in F$ is $t(G)^\mathsf T$. Suppose first that $F$ is meta-Markov. At any decomposition or ancestral-set event, two members $G,H$ having that event admit recombinants $G',H'$ obtained by swapping one of their projections. They belong to $F$ by the Cartesian-product assumption and are unique by reconstruction. Let $R_F\subseteq\mathbb R^F$ be the real span of all vectors
$$
 e_G+e_H-e_{G'}-e_{H'},
$$
where $e_G$ denotes the coordinate unit vector.

**Theorem.**
For every law with support exactly $F$, structural Markov is equivalent to membership in the restricted exponential family (1) if and only if $F$ is meta-Markov and
$$
 R_F=\ker T^\mathsf T. \tag{4}
$$


If $F$ is not meta-Markov, some nonempty event has a nonrectangular projection support. No positive law on $F$ can have independent projections there, but the uniform law on $F$ is exponential. Thus the equivalence fails.

For meta-Markov $F$, the positive conditional probability table of the projections has rank one exactly when every multiplicative rectangle identity holds, as in [Byrne–Dawid (2014/2015), Propositions 3.2 and 5.4](https://arxiv.org/abs/1403.5689v4). Because the projections reconstruct the graph, writing $\log p$ for the vector of log probabilities turns these identities into
$$
 \log p(G)+\log p(H)-\log p(G')-\log p(H')=0.
$$
Hence structural Markov is equivalent to $\log p\in R_F^\perp$. The statistic additivity identities [Byrne–Dawid (2014/2015), Lemma 3.12 and Theorem 5.9](https://arxiv.org/abs/1403.5689v4) imply $R_F\subseteq\ker T^\mathsf T$, or $\operatorname{im}T\subseteq R_F^\perp$. The constant vector lies in $\operatorname{im}T$, so membership in (1) is equivalent to $\log p\in\operatorname{im}T$, including normalization. Equality (4) proves sufficiency. If the inclusion is strict, take $f\in R_F^\perp\setminus\operatorname{im}T$ and normalize $p(G)\propto e^{f(G)}$. Its logarithm differs from $f$ by a constant and therefore lies in $R_F^\perp$ but not $\operatorname{im}T$. This proves necessity.

Equivalently, on meta-Markov supports the criterion is $\dim R_F+\operatorname{rank}T=|F|$. The two six-element examples have $R_F=0$ and statistic rank five. This is a linear criterion for positive real probability laws on a prescribed family, not a classification of all meta-Markov support families.

## Relation to Li's results

Li [Li (2020/2022), Examples 3.1 and 3.2](https://files.sciengine.com/pdfs/1674-7216/A4791A37C2D94465A1D9696C8B380147.pdf), online in 2020 and printed in 2022, explicitly claims that the support weakening in both original conjectures fails. His closure-based Theorems 3.1 and 3.2 also give positive sufficient support conditions. Those contributions are prior work. The negative examples use supports of three undirected graphs and two dagoids, respectively, and infer positivity at a graph or dagoid outside the displayed support. Such an inference does not show failure of (1) on the displayed support, because (1) is normalized on that support.

More concretely, any three distinct binary vectors are affinely independent: a coordinate distinguishing two endpoints of a line segment forces any binary vector on the full affine line to be one endpoint. The three distinct completeness vectors in Example 3.1 therefore have affinely independent images under the invertible Möbius transformation. Their clique vectors are linearly independent because each has coordinate sum one. Every positive probability law on those three graphs consequently belongs to (1). Likewise the two distinct d-clique vectors in Example 3.2 have coordinate sum one and are distinct by [Byrne–Dawid (2014/2015), Theorem 5.8](https://arxiv.org/abs/1403.5689v4), so they are linearly independent and every positive law on them is restricted-exponential.

The issue is therefore specifically that the displayed negative examples do not establish nonfactorization of laws on their own fixed supports under Definition 3.6. We do not question the positive sufficient support results or address a different convention requiring support to arise from an unrestricted global model. The six-element examples and the rank criterion above give explicit within-support statements. Green and Thomas [Green–Thomas (2018)](https://doi.org/10.1093/biomet/asx072) also define a support-normalized exponential family in their study of a weaker structural Markov property, and Kang, Hu and Sun [Kang–Hu–Sun (2023)](https://doi.org/10.3390/math11071590) credit Li's support conditions in related extensions. We make no unconditional priority claim.

## AI Usage
OpenAI Dot developed both fixed-support constructions and the linear rank criterion, compared the precise claims with the original definition and Li's earlier work, and prepared the exposition.

## AI Reviewers
Mathematical proof, exact source definitions and the comparison with Li's primary paper were independently reviewed by a separate OpenAI Dot research agent.
