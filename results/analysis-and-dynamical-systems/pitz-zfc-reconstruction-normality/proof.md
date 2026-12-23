# The question

The *point deck* of $X$ is the set of homeomorphism types of the spaces $X\setminus\{x\}$, for $x\in X$. Pitz produced a compact Hausdorff space with a nonnormal reconstruction under an additional set-theoretic hypothesis and asked whether ZFC suffices (Pitz 2015a, sec. 8, Question 1).

> Are normality or paracompactness non-reconstructible properties?



**Theorem 1**. *In ZFC there are Hausdorff spaces $S$ and $Y$, both of cardinality $\aleph_1$, with identical point decks, even with multiplicities. Every open cover of $S$ has a disjoint clopen refinement, whereas $Y$ is not normal. In fact $S\setminus F\cong Y$ for every finite nonempty $F\subset S$.*



# The blocks

Write $B=\{x\in 2^{\omega_1}:|\operatorname{supp}x|<\infty\}$ with the product subspace topology. This homogeneous group is zero-dimensional and Lindelöf: the sets of points of support at most $n$ are closed in the compact cube and cover $B$. Every open cover of $B$ therefore admits a countable clopen refinement. Subtracting the finitely many earlier sets from each member makes the refinement disjoint. The same holds for any clopen subspace. Halving $B$ at a coordinate gives two clopen copies of $B$.

We recall the obstruction used by Pitz (Pitz 2015a, 2015b): $B\setminus\{0\}$ is not normal. In two disjoint uncountable coordinate sets take the zero vector and the respective unit vectors. Each of these two spaces is $A$, the one-point compactification of a discrete set $I$ of size $\aleph_1$. Their product embeds as a compact, hence closed, subspace of $B$; its points have support at most two. In $A^2\setminus\{(\infty,\infty)\}$ the two axes $I\times\{\infty\}$ and $\{\infty\}\times I$ are disjoint closed sets. A neighborhood of the first contains all but finitely many entries in each row. Choose countably infinitely many rows, then a column outside all their exceptions. A neighborhood of the second axis contains all but finitely many entries in that column, so the two neighborhoods meet. Translation gives the same obstruction for every puncture of $B$.

# A tree sum

Start with one copy of $B$. At each of its points attach countably infinitely many fresh copies of $B$, identifying only their origins with that point. Repeat at every newly introduced point and take the union of the finite stages; add no points at infinity. Call the copies *blocks* and the points *sites*. The bipartite incidence graph of sites and blocks is a tree, with countably infinitely many blocks through every site. Give $S$, the set of sites, the final topology from the blocks: a set is open exactly when its trace on every block is open. Each closed subset of a block is closed in $S$, since its trace on any other block is empty or a singleton. Thus the blocks have their original topology and $S$ is $T_1$. Its cardinality is $\aleph_1$, by induction on the stages.

Let $\mathcal U$ be an open cover of $S$. On the starting block choose a disjoint clopen refinement and label each piece by a member of $\mathcal U$ containing it. Once a site is labeled $U$, continue on each of its outward blocks by assigning $U$ on a clopen neighborhood of that site contained in $U$, and partitioning the clopen complement as before. In this way each site $x$ acquires a label $f(x)\ni x$. The map $f:S\to\mathcal U$ is continuous when $\mathcal U$ is discrete, by the final topology. Its nonempty fibers give a disjoint clopen refinement. Applying this to the two complements of disjoint closed sets separates them, so $S$ is Hausdorff and normal; the disjoint open refinement also proves paracompactness. The space is not compact: its closed block $B$ is a proper dense subspace of the full cube and hence is not compact.

We may root the construction at any block or site. Indeed, a prescribed homeomorphism on a root block extends outward by matching the countably many new blocks at each site and using a translation in each matched block to identify its parent site. Induction at finite depths gives a bijection which, in both directions, is continuous on every block. The same argument starting at a site proves homogeneity and permits arbitrary permutations of the branches incident to that site.

# Why two deletions look like one

Fix $p\in S$, and put $Y=S\setminus\{p\}$. The countably many branches obtained by removing $p$ from the incidence tree form a topological sum in $Y$: each meets any punctured block in either the entire block remainder or the empty set. These are incidence branches, not assertions about connected components of $Y$. By symmetry all summands are homeomorphic. Consequently $Y\cong Y\sqcup Y$. Yet $Y$ contains the *closed* puncture of an incident block and is therefore nonnormal. It is not paracompact, since every paracompact Hausdorff space is normal.

For distinct $p,q$, take a block on their incidence path. The path meets this block at two different sites. Split the block at a coordinate distinguishing those sites; on either side retain all outward branches at the sites of that half. This partitions $S$ into two clopen pieces separating $p$ and $q$. Each piece is a copy of $S$: the root half is itself a copy of $B$, and its outward incidence pattern and final topology are unchanged. Hence $$S\setminus\{p,q\}\ \cong\ (S\setminus\{p\})\sqcup(S\setminus\{q\})
 \ \cong\ Y\sqcup Y\ \cong\ Y,$$ where the first isomorphism uses the two pieces and site homogeneity. Repeating the separation proves the assertion for every finite nonempty $F$. Both decks thus consist of the sole type $[Y]$, occurring $\aleph_1$ times.

The cardinality is best possible among Hausdorff examples. For an infinite countable normal or paracompact Hausdorff space, every card is regular. A Hausdorff competitor $Z$ with that deck is countable and regular: to shrink a neighborhood of $x$, choose $z\ne x$ and disjoint neighborhoods of $x,z$, then shrink within the regular card $Z\setminus\{z\}$ on the $x$ side. The closure avoids $z$ and the shrinking is valid in $Z$. Countable regular spaces are Lindelöf, normal, and paracompact. Finite Hausdorff spaces are discrete.

# Related Work

Pitz’s conditional examples concern $\omega^*$ under CH and its higher-cardinal analogues (Pitz 2015a). His thesis (Pitz 2015b, sec. 4.8) also asks for further ZFC examples of normal spaces all of whose cards are nonnormal. The nonnormal punctures of the block are part of his analysis. Pitz and Suabedissen had already used a metrizable iterated hedgehog to make each card an infinite sum in a reconstruction counterexample for connectedness (Pitz and Suabedissen 2013, Example 2.6); there all cards are normal. Tree sums are an established construction (Bartoš 2019). The point here is that deleting a site in this tree sum produces countably many interchangeable branches, while splitting a block separates any two sites into full copies of the original space. The example is noncompact and does not address the separate questions about $\omega^*$.

# AI Usage

OpenAI Dot developed the tree-sum construction, the finite-puncture argument and the cardinality refinement, and checked the question and its conditional precedents against Pitz’s work.

# AI Reviewers

An independent OpenAI Dot review checked the block topology, the clopen cover refinement, the closed nonnormal punctured subspace, the incidence symmetries and the finite-puncture homeomorphisms, including the finite-support choice of block. No human or proof-assistant verification is claimed.





Bartoš, Adam. 2019. “Tree Sums of Maximal Connected Spaces.” *Topology and Its Applications* 252: 50–71. <https://doi.org/10.1016/j.topol.2018.11.004>.





Pitz, Max F. 2015a. “The Space $\omega^*$ and the Reconstruction of Normality.” arXiv:1501.04913. <https://doi.org/10.48550/arXiv.1501.04913>.





———. 2015b. “Topological Reconstruction and Compactification Theory.” PhD thesis, University of Oxford. <https://ora.ox.ac.uk/objects/uuid:eeac4647-28e2-46b6-8667-92b0d4a8351f>.





Pitz, Max F., and Rolf Suabedissen. 2013. “A Topological Variation of the Reconstruction Conjecture.” arXiv:1311.7625. <https://doi.org/10.48550/arXiv.1311.7625>.




