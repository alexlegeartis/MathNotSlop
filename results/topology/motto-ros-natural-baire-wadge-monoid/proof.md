# A Natural Baire Endomorphism Monoid with Good but Not Very Good Wadge Degrees (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

The continuous endomorphisms of a Baire space equipped with two elementary closed equivalence relations induce a well-quasi-ordered reducibility hierarchy with four pairwise incomparable degrees. The construction works on all Borel subsets in ZFC and on all subsets under the Axiom of Determinacy and dependent choice for reals. It gives a natural realization in the ordinary Baire topology of the hierarchy sought in Motto Ros's 2012 Question 6.3, rather than a transported hierarchy from a different topology.

## Original question and scope

Luca Motto Ros, [*Bad Wadge-like reducibilities on the Baire space*](https://arxiv.org/abs/1212.3005v1), first posted 12 December 2012, asks Question 6.3 on [p. 22](https://arxiv.org/pdf/1212.3005v1#page=22) of the original preprint. The published version, *Fundamenta Mathematicae* 224 (2014), 67–95, [doi:10.4064/fm224-1-4](https://doi.org/10.4064/fm224-1-4), states it on [p. 94](https://www.impan.pl/shop/en/publication/transaction/download/product/88293#page=28):

> Is there any ‘natural’ collection of functions from $\omega^\omega$ into itself (closed under composition and containing id) such that $\operatorname{Deg}(\mathcal F)$ is good but not very good?

Write $X=\omega^\omega$ for Baire space with its usual topology. For a composition-closed collection $\mathcal F$ of self-functions containing the identity, the reducibility $A\le_{\mathcal F}B$ means that $A=f^{-1}(B)$ for some $f\in\mathcal F$. The hierarchy is *good* when it is a well-quasi-order (no infinite strictly descending chain or infinite antichain); in the published source it is *very good* when it is well-founded and satisfies the semi-linear ordering principle
$$
 A\le_{\mathcal F}B\quad\text{or}\quad X\setminus B\le_{\mathcal F}A
 \qquad(A,B\subseteq X).
$$
The original version instead describes very good hierarchies through well-foundedness and antichains of cardinality at most two. The construction below fails both formulations.

The adjective “natural” is qualitative, not an additional formal axiom. We give an ordinary-Baire-continuous, real-codable endomorphism monoid of an elementary relational structure, not an arbitrary ordering imposed on the sets. The question does not require the collection to contain all nonexpansive functions; indeed the source explains that requiring that inclusion in the usual determinacy setting would force very good degrees. As in the source (p. 69), we work on Borel sets in ZFC, or on all subsets in ZF with dependent choice for reals and the Axiom of Determinacy (AD).

An important antecedent is Camerlo and Massaza's [*The Wadge hierarchy on Zariski topologies*](https://doi.org/10.1016/j.topol.2021.107661) (2021), Theorems 23 and 24. They prove that the Wadge hierarchy on every affine curve is a better-quasi-order and construct affine curves with finite antichains of arbitrarily large size. Over $\mathbb C$, one may transport their Zariski-continuous self-functions to Baire space by a bijection. This already supplies the broad abstract good-but-not-very-good reducibility; a Borel bijection in the usual Euclidean standard Borel structure also transports the Borel antichain witnesses. The distinction here is that the functions themselves are continuous for the *usual* topology of Baire space and admit real codes. The Zariski construction uses a different, non-Hausdorff topology, and its transported full monoid need not consist of ordinary-Baire-continuous functions. We do not claim priority for abstract existence of such a hierarchy.

## The construction

**Theorem.** There is an explicit monoid of continuous selfmaps of Baire space, containing every constant map, whose reducibility is a well-quasi-order but has an antichain of four degrees. This holds on all Borel subsets in ZFC and, under AD and dependent choice for reals, on all subsets of Baire space.

**Proof.** Split $X$ into the nonempty clopen sets
$$
 C_i=\{x:x(0)\equiv i\pmod{2}\},\qquad i=0,1.
$$
The homeomorphisms $h_i:X\to C_i$ are given by $h_i(x)(0)=2x(0)+i$ and $h_i(x)(j)=x(j)$ for $j\ge1$. On $X$ consider the two closed equivalence relations
$$
 E_i=\Delta_X\cup(C_i\times C_i),\qquad i=0,1.
$$
Each has one large class $C_i$, with all other classes singletons. Let $\mathcal F$ consist of all continuous selfmaps preserving both relations. This is the endomorphism monoid of the topological relational structure $(X,E_0,E_1)$. It contains the identity and every constant map, and is closed under composition. A continuous map belongs to $\mathcal F$ exactly when, for each $i$, either it maps $C_i$ into $C_i$, or it is constant on $C_i$. Indeed, if the image of $C_i$ contains distinct points, each pair of distinct image points must be in $C_i$ by preservation of $E_i$.

Every continuous selfmap of Baire space is determined by the countably many basic-cylinder inclusions $N_s\subseteq f^{-1}(N_t)$, where $s,t$ range over finite sequences of natural numbers. Thus $\mathcal F$ is real-codable: valid codes determine its maps, and invalid codes can be sent to the identity, yielding a surjection from Baire space onto $\mathcal F$. The monoid does not contain all nonexpansive maps, since swapping the two parity classes by changing the first coordinate and leaving the tail fixed violates preservation of the relations.

For $A\subseteq X$ put $A_i=h_i^{-1}(A\cap C_i)$. Let $\le_W$ denote ordinary continuous Wadge reducibility. If $B$ is nonempty and proper, the exact criterion is
$$
 A\le_{\mathcal F}B
 \quad\Longleftrightarrow\quad
 \forall i\in\{0,1\},\quad
 A_i=\varnothing\ \text{or}\ A_i=X\ \text{or}\ A_i\le_W B_i.
 \tag{1}
$$
In fact, if $A=f^{-1}(B)$ and $A_i$ is nontrivial, $f|_{C_i}$ cannot be constant. It therefore maps $C_i$ into itself, and conjugation by $h_i$ gives an ordinary continuous reduction $A_i\le_W B_i$. Conversely, for each nontrivial component choose a continuous witness of this Wadge reduction and conjugate it to $C_i$. On a trivial component choose a constant value in $B$ if $A_i=X$, or in $X\setminus B$ if $A_i=\varnothing$. The latter values exist because $B$ is nonempty and proper. The two maps assemble continuously on the clopen cover and preserve both equivalence relations. They reduce $A$ to $B$ as required. If $B=\varnothing$ or $B=X$, the only possible $A$ is $B$.

Under Borel determinacy, ordinary Wadge reducibility of Borel sets is a well-quasi-order, and under AD with dependent choice for reals the same holds for all subsets. This is the classical Wadge order and well-foundedness theorem, recalled in Motto Ros's article and in [Carroy–Motto Ros–Scamperti (2025)](https://doi.org/10.1017/jsl.2023.31). The product of two well-quasi-orders is a well-quasi-order: in a sequence of pairs, apply infinite Ramsey's theorem to whether an earlier first coordinate is below a later one. There is an infinite subsequence of increasing first-coordinate comparisons, since the other homogeneous alternative is impossible in a well-quasi-order. On that subsequence the second-coordinate well-quasi-order supplies an increasing pair. Here one uses the equivalent sequence formulation of well-quasi-ordering; a sequence without any increasing pair has by infinite Ramsey a descending or incomparable subsequence.

Any componentwise pair of Wadge reductions combines to a reduction in $\mathcal F$, including when one or both components are trivial. Thus for any infinite sequence $A^0,A^1,\ldots$ of subsets in the family under consideration the product argument yields $m<n$ with $A_i^m\le_W A_i^n$ for both $i$ and hence $A^m\le_{\mathcal F}A^n$. This proves that the $\mathcal F$-hierarchy is good.

Finally put $U=X\setminus\{0^\omega\}$ and $V=\{0^\omega\}$, so $U$ is open but not closed and $V$ is closed but not open. In the four sets
$$
  h_0(U_{\varepsilon_0})\cup h_1(U_{\varepsilon_1}),
 \qquad \varepsilon\in\{0,1\}^2,\quad U_0=U,\ U_1=V,
$$
the components are all nontrivial. A continuous reduction of $U$ to $V$ would make $U$ closed, and a continuous reduction of $V$ to $U$ would make $V$ open. Two distinct binary choices disagree in a coordinate, so (1) precludes reductions in either direction. The four degrees are pairwise incomparable. Moreover for the choices $(U,U)$ and $(U,V)$, the first set does not reduce to the second; the complement of the second, with components $(V,U)$, does not reduce to the first either. The semi-linear ordering principle fails. $\square$

## Related work

Motto Ros and Schlicht, [*Lipschitz and uniformly continuous reducibilities on ultrametric Polish spaces*](https://doi.org/10.1515/9781614518044.213) (2014), Corollary 5.7(2), [pp. 35–36 of the author manuscript](https://home.mathematik.uni-freiburg.de/mottoros/pdf/131028Lip_and_UCont_reducibilities_on_ultrametric_Polish_spaces.pdf#page=36), obtained a good but not very good hierarchy for a restricted class of open and closed subsets of Cantor space. On p. 36 they explicitly left the full all-Borel (or AD powerset) problem for reducibilities on Polish spaces open. Example 5.8 constructs preorders with the required order behavior on Baire space but expressly drops the requirement that a preorder be induced by a single function collection through inverse images. Our construction realizes the desired behavior by an actual continuous endomorphism monoid. It does not answer the distinct question for reducibilities induced by a metric.

Motto Ros, Schlicht and Selivanov, [*Wadge-like reducibilities on arbitrary quasi-Polish spaces*](https://doi.org/10.1017/S0960129513000339) (2015), [arXiv:1204.5338v2](https://arxiv.org/pdf/1204.5338v2), Lemma 5.7 and Proposition 5.8(1), supply standard well-quasi-order extension arguments. Their Corollary 5.10 gives good-but-not-very-good hierarchies of $k$-partitions for $k\ge3$, rather than binary subsets under the present monoid. Their Propositions 5.33–5.34 also give such a continuous Wadge hierarchy on a specific non-Polish countable $\omega$-algebraic space formed by disjoint finite chains with an adjoined common bottom and top. Thus neither the general order-theoretic phenomenon nor the elementary product mechanism is new.

Besides the Zariski result of Camerlo and Massaza discussed above, Camerlo, Damiani and Duparc's [*Wadge reducibility on the compact complement topology*](https://doi.org/10.1007/s40574-024-00449-0) (2025) concerns a non-Hausdorff topology on Baire space. Corollary 17 establishes failure of the very-good condition in that topology, and the stronger better-quasi-order property is conjectured there. Carroy, Motto Ros and Scamperti's 2025 paper classifies ordinary Wadge hierarchies on zero-dimensional Polish spaces when *all* continuous maps are allowed. The residual here is the explicitly specified submonoid in the usual Baire topology. No firstness claim is made for the abstract hierarchy, and no other question about metric-induced classes is addressed.

## AI Usage

OpenAI Dot developed the construction and proof, searched the related literature, and prepared this note.

## AI Reviewers

Two independent OpenAI Dot researchers verified the proof and exact source statement; the second reviewed without knowledge of the first verdict. The first review identified the earlier Zariski-topology result and the precise earlier quasi-Polish example, which are credited above. The review concerns the stated natural continuous monoid and scoped literature, not an absolute priority claim.

## References

1. Luca Motto Ros. *Bad Wadge-like reducibilities on the Baire space*. Fundamenta Mathematicae 224 (2014), 67–95. [doi:10.4064/fm224-1-4](https://doi.org/10.4064/fm224-1-4); [arXiv:1212.3005v1](https://arxiv.org/abs/1212.3005v1).
2. Luca Motto Ros and Philipp Schlicht. *Lipschitz and uniformly continuous reducibilities on ultrametric Polish spaces*. In Logic, Computation, Hierarchies, Ontos Mathematical Logic 4 (2014), 213–258. [doi:10.1515/9781614518044.213](https://doi.org/10.1515/9781614518044.213); [arXiv:1302.1356](https://arxiv.org/abs/1302.1356).
3. Luca Motto Ros, Philipp Schlicht and Victor Selivanov. *Wadge-like reducibilities on arbitrary quasi-Polish spaces*. Mathematical Structures in Computer Science 25 (2015), 1705–1754. [doi:10.1017/S0960129513000339](https://doi.org/10.1017/S0960129513000339); [arXiv:1204.5338v2](https://arxiv.org/abs/1204.5338v2).
4. Riccardo Camerlo and Carla Massaza. *The Wadge hierarchy on Zariski topologies*. Topology and its Applications 294 (2021), 107661. [doi:10.1016/j.topol.2021.107661](https://doi.org/10.1016/j.topol.2021.107661).
5. Riccardo Camerlo, Fernando Damiani and Jacques Duparc. *Wadge reducibility on the compact complement topology*. Bollettino dell'Unione Matematica Italiana 18 (2025), 85–108. [doi:10.1007/s40574-024-00449-0](https://doi.org/10.1007/s40574-024-00449-0).
6. Raphaël Carroy, Luca Motto Ros and Salvatore Scamperti. *A classification of the Wadge hierarchies on zero-dimensional Polish spaces*. Journal of Symbolic Logic 90 (2025), 887–917. [doi:10.1017/jsl.2023.31](https://doi.org/10.1017/jsl.2023.31); [arXiv:2302.01319](https://arxiv.org/abs/2302.01319).
