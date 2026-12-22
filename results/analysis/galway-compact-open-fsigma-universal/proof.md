# The question

Good, Marsh, McCluskey, and McMaster (Good et al. 2007, Question 1.4, no. 1004) ask: “Characterise those spaces that have an open $F_\sigma$ universal parametrised by a compact space.” Their discussion formulates the question for Tychonoff spaces and asks whether metacompactness is necessary. An open $F_\sigma$ universal is an open $F_\sigma$ subset $U\subset X\times K$ for which every open $F_\sigma$ subset of $X$ is a section $U_k$. A development is a sequence of open covers whose stars at each point form a neighborhood base.

# Characterization

The forward implication was known (Gartside and Marsh 2004); we prove the converse and disprove necessity of metacompactness.

#### Sufficiency (no separation hypothesis on $X$).

Let $\tau$ be the topology of $X$, and take $K$ to be the family of downward-closed subsets $I$ of $(\tau,\subseteq)$, as a subspace of the cube $\{0,1\}^{\tau}$. It is compact Hausdorff: a violation $G\subseteq H,\ H\in I,\ G\notin I$ defines an open cylinder. Set $$U=\{(x,I):x\in H\text{ for some }H\in I\}.$$ It is open by the product-cylinder description, and any open $V$ is represented by $I=\{G\in\tau:G\subseteq V\}$. For a development $(\mathcal G_n)$, put $$E_n=\{(x,I):\text{each }G\in\mathcal G_n\text{ with }x\in G\text{ belongs to }I\}.$$ The complement is the union of open rectangles $G\times\{I:G\notin I\}$. Each $E_n\subseteq U$ since $\mathcal G_n$ covers $X$. If $(x,I)\in U$, select $x\in H\in I$, then find $n$ with $\operatorname{St}(x,\mathcal G_n)\subseteq H$. Downward closure gives $(x,I)\in E_n$. Thus $U=\bigcup_n E_n$ represents all opens and is open $F_\sigma$.

#### Necessity (self-contained; already known in original source).

Suppose $U=\bigcup_n E_n$ is an open $F_\sigma$ universal for a compact $K$, with each $E_n$ closed in $X\times K$. For each $n,z$ use the compact fiber $E_n(z)\subset U_z$ and openness to obtain a neighborhood $W_0\ni z$ and an open $J\subset K$ containing $E_n(z)$ with $W_0\times J\subset U$. (If the fiber is empty, take $J=\varnothing$.) Closedness and compactness show $E_n(w)\subset J$ for all $w$ in some neighborhood of $z$, since the projection to $X$ of $E_n\cap(X\times(K\setminus J))$ is closed. Shrink $W_0$ accordingly and collect these $W$ into an open cover $\mathcal W_n$. If $(x,k)\in E_n$, every $W\in\mathcal W_n$ containing $x$ has $k\in J$ for its own $J$, hence $W\subset U_k$. Given any neighborhood of $x$, choose a cozero neighborhood $V$ inside it (Tychonoff); it is open $F_\sigma$ and equals some $U_k$. More generally it is enough that open $F_\sigma$ sets form a base, or that the universal is required to represent all opens (then take $V$ to be the given open neighborhood, with no separation hypothesis). An index $n$ with $(x,k)\in E_n$ gives the desired subordinate star. Thus $(\mathcal W_n)$ is a development. This direction needs compact, not necessarily Hausdorff, parameters.

#### Nonmetacompact example.

The Niemytzki (Moore) plane is Tychonoff. Its development takes all tangent boundary neighborhoods of radius $1/n$ with ordinary interior Euclidean balls of radius at most $1/n$ contained in the interior. At a boundary point only its own tangent member contributes to its star; at each interior point tangent members are eventually absent since height exceeds $2/n$. The plane has a countable dense set in its interior, but its boundary is uncountable closed discrete, so it is not Lindelöf. Every point-finite family of nonempty open sets in a separable space is countable (assign each member a point of the fixed countable dense set), and thus a separable metacompact space is Lindelöf. Therefore the plane is not metacompact, yet by the theorem has a compact universal.

For the weaker open-$F_\sigma$-only requirement, necessity is established with an open $F_\sigma$ base.

# Related Work

Gartside and Marsh (Gartside and Marsh 2004) proved necessity for $\sigma$-compact parameters in the Tychonoff setting and proved sufficiency when the developable space is also metacompact. The downset cube removes that extra hypothesis for open $F_\sigma$ universals. It does not concern zero-set or regular-open universals.

# AI Usage

OpenAI Dot developed the downset cube and closed star tests, derived the compact-fiber converse, and checked the original question and the preceding necessity result.

# AI Reviewers

An independent reviewer checked the cube, converse, Niemytzki example and exact scope.





Gartside, Paul, and Andrew Marsh. 2004. “Compact Universals.” *Topology and Its Applications*. <https://doi.org/10.1016/j.topol.2004.01.002>.





Good, Chris, Andrew Marsh, Aisling McCluskey, and Brian McMaster. 2007. “Problems from the Galway Topology Colloquium.” In *Open Problems in Topology II*, edited by Elliott Pearl, 679–90. Elsevier. <https://doi.org/10.1016/B978-044452208-5/50063-6>.




