# Original question

A graph class is *decomposable* if a graph is in the class exactly when all its connected components are, and *bridge-addable* if adding one edge between two components preserves membership. The fragment size $\operatorname{frag}(G)$ is the number of vertices outside a largest component. McDiarmid asked for an absolute bound on its expectation for a uniformly sampled *unlabelled* member of a decomposable, bridge-addable class (McDiarmid 2014, Conjecture 3, p. 708).

> There is a constant $c$ such that, if $\mathcal A$ is decomposable and bridge-addable and $\widetilde R_n\in_u\widetilde{\mathcal A}$, then $\mathbb E[\operatorname{frag}(\widetilde R_n)]\le c$. *[McDiarmid (2014), Conjecture 3, p. 708](https://publications.mfo.de/bitstream/handle/mfo/3402/OWR_2014_12.pdf?sequence=1#page=74)*

# Related Work

Later he asked whether a single bound depending on the class suffices, and separately for an absolute asymptotic bound (McDiarmid 2020, Conjectures 3 and 4). The latter note contrasts the conjecture with the known labelled bound and gives examples with large expectation at one size, by changing the class with the size. Here the same class has unbounded expectation. A targeted search through December 2026 did not locate an earlier refutation of the fixed-class conjecture.



**Theorem 1**. *There is a decomposable, bridge-addable graph class $\mathcal A$ such that, if $\widetilde R_n$ is uniform over its unlabelled $n$-vertex members, then $$\mathbb E\operatorname{frag}(\widetilde R_n)\ge c\frac{n}{(\log n)^2}$$ for an absolute $c>0$ and infinitely many $n$.*



# Many atoms with few vertex orbits

An atom will be a connected bridgeless graph. Fix an integer $t\ge32$, and put $q=64t$, $s=2^t$, and $k=qs$. Use the labelled vertex set $\{1,\ldots,q\}\times\mathbb Z/s\mathbb Z$. Make each fibre a clique and join every vertex of a fibre to every vertex of the next. For each remaining pair $i<j$, choose independently a subset $A_{ij}\subseteq\mathbb Z/s\mathbb Z$ and join $(i,u)$ to $(j,v)$ exactly when $v-u\in A_{ij}$. The forced edges alone give a connected bridgeless graph, and adding edges preserves that property. Every resulting graph has at most $q$ vertex orbits, since simultaneous cyclic translation acts transitively on each fibre.

The sets $A_{ij}$ give distinct labelled graphs. There are $(q-1)(q-2)/2\ge q^2/3$ such pairs, so the number $M$ of distinct isomorphism types is at least $2^{kq/3}/k!$. In particular, as $\log_2 k=t+6+\log_2 t\le2t$, $$\log_2 M\ge kq/3-k\log_2 k>19kt.                       \tag{1}$$

# One fixed graph class

Begin the allowed list of atoms with the single vertex. Iteratively choose $t$ so that $k$ exceeds twice the previous chosen size and $$t\ge32+2\log_2(P+1),$$ where $P$ is the number of previously chosen atom types. Append all $M$ atom types of size $k$ constructed above. Define $\mathcal A$ to consist of graphs all of whose components after deletion of all bridges are among the allowed types. It is decomposable. Adding an edge between different components only inserts a bridge and preserves these components after deletion, so the class is bridge-addable.

Fix a chosen size $k$ and count members at order $2k$. No atom from a later stage fits. With exactly two atoms of size $k$, the graph is either their disjoint union or a single-bridge join. The disconnected count is exactly $D=M(M+1)/2$, and each has fragment size $k$. For each unordered pair of types there are at most $q^2$ joins up to isomorphism: the endpoints need only be chosen up to their respective automorphism orbits. This also upper-bounds the count when the two types agree. Thus there are at most $q^2D$ connected members with two current atoms.

For completeness, the members with at most one atom of size $k$ admit the following overcount. Number their at most $2k$ atoms arbitrarily. Contract the atoms to get a forest: a cycle of contracted edges would contain a bridge on a cycle of the original graph. Represent it by a rooted parent array with at most $(2k+1)^{2k}$ choices. Give each atom its old type among $P$ possibilities, apart from a possible single exceptional atom with one of $M$ types. Fix one vertex numbering for each representative type. For each bridge choose its two endpoint numbers, at most $k^2$ choices. Allowing all possible numbers of atoms, the optional location, and the optional new type, the count $E$ satisfies $$E\le (M+1)(2k+1)^{8k}P^{2k}\le(M+1)2^{18kt}.$$ Indeed $\log_2(2k+1)\le2t+2$ and $2\log_2P\le t-32$. This encoding only overcounts; it does not select a canonical labelling of a given member. By (1), $E\le D$.

Hence the $D$ disjoint unions with fragment size $k$ have probability at least $1/(q^2+2)$. In particular $$\mathbb E\operatorname{frag}(\widetilde R_{2k})
 \ge \frac{k}{q^2+2}
 \ge \frac{k}{(64\log_2 k)^2+2}.$$ The selected sizes are unbounded. Both later fragment conjectures therefore fail in the same class, as does the 2014 assertion. The construction does not address the separate conjectures about connectivity probability.

# AI Usage

OpenAI Dot developed the cyclic-fibre construction, the sparse sequence of allowed atom sizes, and the unlabelled counting argument. The proof uses no computer-assisted verification.

# AI Reviewers

A separate OpenAI Dot researcher verified the exact 2014 and 2020 formulations, the bridgeless atom construction and its orbit count, the recursive choice of sizes, and the unlabelled counting bounds giving the divergent fragment expectation.





McDiarmid, Colin. 2014. “Connectivity for an Unlabelled Bridge-Addable Graph Class.” Oberwolfach Report 12/2014, p. 708. <https://publications.mfo.de/bitstream/handle/mfo/3402/OWR_2014_12.pdf?sequence=1#page=74>.





———. 2020. “Connectivity for an Unlabelled Bridge-Addable Graph Class.” arXiv:2001.05256. <https://arxiv.org/abs/2001.05256>.




