# Rational Edge Lengths Are Not Dense for the Octahedral Graph

**Alexey Kravatskiy · 14 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

In 2008 Geelen, Guo and McKinnon asked whether every placement of a planar graph can be approximated by one with rational coordinates and rational edge lengths. We give a negative answer using the strong Bombieri–Lang theorem in a preprint of OpenAI. For the octahedral graph, even placements with rational edge lengths and unrestricted real coordinates lie in a proper algebraic subset. The same obstruction applies to the square of every cycle of length at least five. Deleting any edge restores rational approximation.

## The approximation question

A placement of a simple graph $G=(V,E)$ assigns a point $p_v\in\mathbb{R}^2$ to each labelled vertex. Geelen, Guo and McKinnon [4, Property 3.1 and §4] conjectured that for every planar graph, every placement $p$ and every $\varepsilon>0$ there is a placement $p'$ with rational coordinates and rational edge lengths such that $\|p'_v-p_v\|<\varepsilon$ at every vertex. They proved this for graphs of maximum degree at most three. Benediktovich [1] extended the result to connected graphs of maximum degree four with at least one vertex of smaller degree.

We separate the geometric argument from its arithmetic input. By *weak Bombieri–Lang* we mean that the rational points of a geometrically integral projective variety of general type of positive dimension over $\mathbb{Q}$ are not Zariski dense.

**Proposition 1.** Assume weak Bombieri–Lang. Let $G=C_n^2$, $n\ge5$, where two vertices are joined if their cyclic distance is one or two. A nonzero polynomial in the $2n$ real coordinates, with rational coefficients, vanishes on every placement whose edge lengths are all rational multiples of a common positive real number.

**Theorem 2.** The planar approximation conjecture of Geelen, Guo and McKinnon fails for the octahedral graph $C_6^2=K_{2,2,2}$ and for every antiprism graph $C_{2m}^2$, $m\ge3$. Each of these graphs has a nonempty open set of crossing-free drawings that cannot be approximated by rational-length drawings even if the new vertex coordinates are unrestricted. Every proper subgraph of each of these graphs has the original approximation property.

*Proof.* Apply Theorem C(i) of the preprint [6] with $K=K'=\mathbb{Q}$ and $D=\varnothing$. It gives finiteness off a proper closed subset, hence the arithmetic hypothesis of Proposition 1. The odd and even vertices of $C_{2m}^2$ form the two rims of an antiprism. Its crossing-free straight-line drawings in general position form a nonempty Euclidean open set, which cannot be contained in the zero set of a nonzero polynomial. The complement of that zero set in the drawing space contains the required open set.

Every connected component of a proper subgraph of a connected $4$-regular graph has maximum degree at most four and a vertex of smaller degree. Otherwise that component would already be the whole graph. Apply [1, 4] to each component. ∎

Harborth asks for *one* integral-length drawing, not density. In fact Chang and Sun [2] proved existence for all $4$-regular planar graphs. Kleber's additional requirement of integer coordinates for one drawing [5, Conjecture 1.6] is also distinct. Our use of distance covers is related to the work of Tao [9] and Shaffaf [8] on the Erdős–Ulam problem. Here all the vertices move, and only the $2n$ specified distances are constrained.

The proof studies the projective variety of edge lengths. We first determine a general placement from its squared lengths up to similarity, then resolve the hyperplanes along which taking square roots introduces branching. The last step is to show that the resulting variety remains of general type after we forget the choice of orientation.

## The projective length variety

Put $d=n-2$, $W=\mathbb{Q}^n/\mathbb{Q}(1,\ldots,1)$ and $P=\mathbb{P}(W)=\mathbb{P}^d$. For $e=ij$ write $\ell_e(z)=z_i-z_j$, with either orientation fixed. On $P\times P$ consider the rational map

$$
 q(z,w)=[\ell_e(z)\ell_e(w)]_{e\in E}\in\mathbb{P}^{2n-1}.
$$

Let $M$ be the closure of its image. In complex coordinates $z_j=x_j+\mathrm i y_j$, $w_j=x_j-\mathrm i y_j$, the entries are squared lengths for the quadratic form $x^2+y^2$. We use this form over $\mathbb{C}$ without complex conjugation. The map $q$ is defined over $\mathbb{Q}$.

**Lemma 3.** The map $q$ induces a birational map $(P\times P)/\langle\iota\rangle\dashrightarrow M$ where $\iota$ interchanges the factors.

*Proof.* Work over $\mathbb{C}$. For a general framework, any other framework with the same projective measurements can first be scaled to match all squared edge lengths. Its first three points form a congruent triangle, so a translation and an orthogonal map make them agree with $p_1,p_2,p_3$. For $j=4,\ldots,n$, the distances to the preceding two vertices give exactly two possible positions, exchanged by reflection in the line of these vertices. We exclude isotropic lines and degenerate triangles throughout.

More precisely, write $R_j$ for reflection in the *original* line $p_{j-2}p_{j-1}$. Let $T_3=1$ and $T_j=T_{j-1}R_j^{\epsilon_j}$, $\epsilon_j\in\{0,1\}$. The $j$th new position is $T_jp_j$, since $T_{j-1}$ already sends the preceding pair to its new position. If the word is nontrivial, let $k$ be its last nonzero index. The closing edge $n1$ requires

$$
 \|p_n-T_n^{-1}p_1\|^2=\|p_n-p_1\|^2.
$$

As $T_n$ is independent of $p_n$, this can hold identically only if $T_np_1=p_1$. But $T_n=T_{k-1}R_k$, where $T_{k-1}$ does not depend on $p_{k-1}$. Varying $p_{k-1}$ varies $R_kp_1$ since $p_1\ne p_{k-2}$. Thus each nontrivial word is excluded by a proper algebraic condition. There are only finitely many words.

In the coordinates $z,w$, the two null lines of the form $zw$ are either preserved separately or exchanged by a similarity. Hence translations, independent rescalings and interchange exhaust the generic ambiguity. The induced map has generic degree one in characteristic zero. This also proves birationality over $\mathbb{Q}$. ∎

Let $M^\circ$ be the part of $M$ with all entries nonzero. Let $L$ be the projective closure of its inverse image under coordinatewise squaring. For a fixed reference edge $e_0$, put

$$
 f_e(z)=\ell_e(z)/\ell_{e_0}(z),\qquad
 u_e^2=f_e(z) f_e(w) \quad(e\ne e_0).
$$

The $2n-1$ radicands are independent modulo squares even over $\mathbb{C}(P\times P)$: at $\{\ell_e(z)=0\}$ precisely the indicated radicand has odd order among the list. These radicands are the pullbacks of the corresponding coordinate ratios on $M$. Any square-class relation on $M$ would pull back to one on $P\times P$. Adjoining their square roots thus gives degree $2^{2n-1}$ over either function field. The inverse image over $M^\circ$ is finite étale, and its generic algebra remains a field after extending the constants to $\mathbb{C}$. Every component dominates the base by flatness. Hence $L$ is geometrically integral. By Lemma 3, $L$ is birational to the quotient of the above cover by $\iota$, lifted by *fixing* all $u_e$. Indeed the fixed field contains $\mathbb{Q}(M)(u_e:e\ne e_0)$ and the two fields have the same degree over $\mathbb{Q}(M)$.

## Resolving the branching arrangement

In each copy of $P$ take the hyperplanes $H_e=\{\ell_e=0\}$. Blow up the strict transforms of all nonempty intersections of codimension at least two in increasing dimension. Denote the morphism by $\pi:X\to P$, the pullback of a hyperplane class by $H$, and the reduced total boundary by $B$. For each proper nonempty flat $F$ let $B_F$ denote its divisor, including strict transforms of hyperplanes. This is the maximal wonderful model of the arrangement [3]; $X$ is smooth and $B$ has simple normal crossings. One can see this locally by restricting to hyperplanes through a given point and dividing out the common linear direction. The resulting central arrangement is first blown up at its origin. The blowup is the total space of $\mathcal O(-1)$ over a smaller projective space, and the remaining blowups are pullbacks of the corresponding projective arrangement blowups. Induction gives normal crossings, with the zero section transverse to the pulled-back boundary.

Write $r(F)=\operatorname{codim} F$, $m(F)=\#\{e:F\subset H_e\}$. At the generic point of the flat the previous blowups have made no change. Thus the discrepancy over $P$ of $B_F$ for $r(F)\ge2$ is $r(F)-1$, and the order of the pullback of $H_e$ there is precisely $\mathbf1_{F\subset H_e}$. Consequently,

$$
 K_X+\tfrac12 B\ \sim_{\mathbb{Q}}\ H+
 \sum_{r(F)\ge2}\left(r(F)-1-\tfrac{m(F)-1}{2}\right)B_F,
\tag{1}
$$

because $K_P+\frac12\sum_{e\in E}H_e\sim_{\mathbb{Q}}(-(n-1)+n)H_P=H_P$.

**Lemma 4.** The only negative coefficients in (1) are $-1/2$ above the $n$ points where all but one vertex coincide. The divisor $K_X+B/2$ is big.

*Proof.* Every set $S$ with $2\le |S|\le n-2$ has at least six edges to its complement. Indeed, encode membership by a cyclic binary string. If there are two transitions, both runs have length at least two and four distance-two edges also cross the cut. With four transitions the distance-two edges cannot all be monochromatic, since then the string would have period two, giving either zero or $n$ transitions. The graph of distance-two edges is $2$-regular, so at least two such edges cross. Six or more transitions suffice on their own. Thus $|E(G[S])|\le 2|S|-3$.

Each flat corresponds to a partition into connected blocks of equal coordinates, not all in one block. For nontrivial blocks $S_1,\ldots,S_b$,

$$
 r=\sum_i(|S_i|-1),\qquad m=\sum_i|E(G[S_i])|.
$$

If all $|S_i|\le n-2$, then $m\le2r-b\le 2r-1$. If one block has size $n-1$, it is connected and $r=n-2$, $m=2n-4=2r$; its flat is a point. These are exactly the $n$ stated points.

Write $E_i$ for the corresponding exceptional divisors. On the blowup of these points the space of degree $2k$ forms vanishing to order at least $k$ at all of them has dimension at least

$$
 \binom{2k+d}{d}-n\binom{k+d-1}{d}
 =\frac{2^d-n}{d!}k^d+O(k^{d-1}).
$$

The leading coefficient is positive for $n\ge5$. No later blowup centre is contained in one of these exceptional divisors: it still dominates a positive-dimensional flat. Hence $H-\frac12\sum E_i$ is the pullback of a big divisor. The other terms in (1) are effective. ∎

## The simultaneous cover and the involution

Let $p:Y\to X\times X$ be the normalization in the extension defined by the $u_e$, and write $Z=Y/\langle\iota\rangle$. These are projective varieties. We work geometrically over $\mathbb{C}$ to determine their Kodaira dimensions.

**Lemma 5.** The branch divisor of $p$ is exactly the union of the two pullbacks of $B$, all ramification indices in codimension one being two there. Both $Y$ and $Z$ have canonical singularities, and $Y\to Z$ is unramified in codimension one.

*Proof.* Let $I_F=\{e:F\subset H_e\}$. It is nonempty and not all of $E$, since the graph is connected and full coincidence is absent from $P$. The vector of orders modulo two of the radicands along a divisor from either factor is

$$
 v_F=(\mathbf1_{e\in I_F}-\mathbf1_{e_0\in I_F})_{e\ne e_0}
       \ \in\ \mathbb{F}_2^{2n-1}.
$$

It is nonzero. At a generic point adjoining square roots therefore has ramification index two: after one square root of a uniformizer is extracted, the remaining roots are those of units and give only unramified extensions. Elsewhere in codimension one all radicands are units. This justifies using the reduced boundary in (1).

Locally at any point choose coordinates $t_1,\ldots,t_{2d}$ on the base with boundary $t_1\cdots t_s=0$. Analytically each radicand is a Laurent monomial in these $s$ parameters times a unit admitting a square root. Extract $a_j^2=t_j$ for $j\le s$, leaving the remaining coordinates unchanged. The resulting chart is smooth. Each local component of the normalization is its quotient by the subgroup

$$
 H_0=\ker\left(\mathbb{F}_2^s\longrightarrow\mathbb{F}_2^{2n-1},
                       \quad e_j\longmapsto v_{F_j}\right)
$$

acting by sign changes: these are precisely the signs fixing every chosen square root of a radicand. The invariant local ring is normal, finite over the base and has the required field of fractions. Different choices of square-root branches may select different components. Independence of the $v_{F_j}$ is not required; in particular the same flat may occur in both factors. Since each vector is nonzero, every nonidentity element of $H_0$ changes at least two signs. Its age is at least one, where age is the sum of the numbers $\alpha\in[0,1)$ for the eigenvalues $\exp(2\pi\mathrm i\alpha)$, with multiplicities.

A fixed point of $\iota$ lies over the diagonal in $X\times X$, of codimension $d\ge3$. Finiteness of $p$ rules out any fixed divisor. Away from fixed points the preceding local calculation applies to $Z$ as well. At a fixed point use identical coordinates on the two factors at the common image in $X$. For each $f_e$ choose a local monomial expression and a square root of its unit in the first factor, and the identical choice in the second. The products defining $u_e$ then admit symmetric square roots on the smooth chart, up to a constant sign. Interchange of the two coordinate lists lifts the specified involution fixing every $u_e$ and normalizes $H_0$. The local quotient for $Z$ is therefore by the group generated by $H_0$ and this interchange. Each element outside $H_0$ exchanges $d$ coordinate pairs, possibly with signs. On each pair its eigenvalues are $1,-1$ or $\mathrm i,-\mathrm i$. Its age is at least $d/2$. There are no quasireflections. The Reid–Shepherd-Barron–Tai criterion [7, §4] gives the claim for both quotients. ∎

*Proof of Proposition 1.* By the codimension-one ramification calculation, with $\mathrm{pr}_i$ denoting the projections,

$$
 K_Y\sim_{\mathbb{Q}}p^*
 \left(\mathrm{pr}_1^*(K_X+\tfrac12B)+
       \mathrm{pr}_2^*(K_X+\tfrac12B)\right).
$$

This is big by Lemma 4 and the product formula for sections. As $Y\to Z$ is finite and unramified in codimension one, $K_Y$ is the pullback of $K_Z$, so $K_Z$ is big. The canonical singularities shown in Lemma 5 ensure that a resolution of $Z$ still has big canonical divisor. Thus $L$, birational to $Z$, is of general type, and $\dim L=2d$.

By weak Bombieri–Lang the closure $A$ of $L(\mathbb{Q})$ is proper in $L$. Its image under coordinatewise squaring is proper in $M$ because the map is finite. Take a homogeneous polynomial over $\mathbb{Q}$ vanishing on this image but not identically on $M$. Substitute the squared distances and multiply by their product to cover any zero-length edges. This gives the required nonzero polynomial: complex placements dominate $M$ by the invertible change to the independent $z,w$ coordinates, and real placements are Zariski dense in complex coordinate space. Each real placement with all lengths nonzero and commensurable gives a rational projective *length* vector in $L$, regardless of its coordinates. No arithmetic lifting of the placement is needed. ∎

## Extension to four-regular graphs

**Corollary 6.** Let $G$ be a finite simple four-regular graph on $n$ vertices, such that every edge cut with at least two vertices on either side has size at least six. Under the arithmetic input of Theorem 2, placements with edge lengths commensurable over $\mathbb Q$ lie in a proper real algebraic subset. If $G$ is planar, rational approximation fails on an open set of its crossing-free drawings. This includes the line graph of every simple three-connected cubic planar graph, for example the cuboctahedral graph.

*Proof.* The cut hypothesis gives $|E(G[S])|\le2|S|-3$ for $2\le |S|\le n-2$. In particular $G$ is connected, and deleting at most two vertices cannot disconnect it. If it did, no remaining component could be a singleton, since each vertex has four neighbours. Each of at least two components would then have at least six edges into the deleted set, which is incident to at most eight edges going out. Hence $G$ is three-connected.

For each edge $e$, choose two mutually disjoint edges of $G-e$. They exist: a family of pairwise intersecting edges of a simple graph is contained in a star or a triangle, but $G-e$ has $2n-1\ge9$ edges and maximum degree four. Delete the chosen edges and $e$. The remaining graph has $2n-3$ edges; on subsets of sizes $2$ through $n-2$ the cut hypothesis gives the required sparsity, and on any $n-1$ vertices at least one deleted edge was internal, since the two chosen edges do not share a vertex. Thus the remaining graph is Laman and generically rigid by Laman's theorem. This works for every edge $e$, so $G$ is redundantly rigid. The [Jackson–Jordán theorem](https://doi.org/10.1016/j.jctb.2004.11.002) and [Gortler–Thurston's complexification theorem](https://arxiv.org/abs/1212.6685) imply generic global rigidity over $\mathbb C$. This replaces the reflection argument in Lemma 3: projectively equal generic squared edge lengths can first be scaled to equal lengths squared, after which the frameworks are congruent over $\mathbb C$. Hence the same quotient by interchange is birational to the projective squared-length variety.

The proof of Lemma 4 uses only the internal-edge inequality and the $n-1$ blocks; each such block in $G$ is connected by three-connectivity. It gives exactly the same possible negative discrepancy divisors and the same bigness bound. The cover and its interchange quotient in Lemma 5 depend only on the arrangement and the birational statement, so the proof of Proposition 1 applies.

For the final assertion, let $G$ be the line graph of a simple three-connected cubic graph $H$. Partition the edges of $H$ into two colours with at least two edges of each colour. Each vertex of $H$ incident to both colours contributes two edges to the cut in $G$, and all other vertices contribute none. If there were at most two such mixed vertices, deleting them would leave a connected graph all of whose vertices have the same pure colour. Edges of the other colour could only join mixed vertices, giving at most one edge, a contradiction. Thus the cut in $G$ has size at least six. The line graph of a cubic planar graph is planar: in a planar embedding, replace each vertex by a triangle in a small neighbourhood and then contract each of the links that came from the original edges. The line graph of the cube is the cuboctahedral graph. ∎

## AI Usage
OpenAI Dot developed the reduction, checked its steps and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results. The arithmetic input is Theorem C(i) of [6].

## References

1. V. I. Benediktovich, [On rational approximation of a geometric graph](https://doi.org/10.1016/j.disc.2013.06.018), Discrete Math. **313** (2013), 2061–2064.
2. D. J. Chang and T. Sun, [Harborth's conjecture for 4-regular planar graphs](https://doi.org/10.4230/LIPIcs.GD.2024.38), GD 2024, LIPIcs **320** (2024), 38.
3. C. De Concini and C. Procesi, [Wonderful models of subspace arrangements](https://doi.org/10.1007/BF01589496), Selecta Math. (N.S.) **1** (1995), 459–494.
4. J. Geelen, A. Guo and D. McKinnon, [Straight line embeddings of cubic planar graphs with integer edge lengths](https://www.math.uwaterloo.ca/~jfgeelen/Publications/straightline.pdf), J. Graph Theory **58** (2008), 270–274.
5. S. Kintali, [On the Harborth conjecture. Part I. Quadrilaterals](https://arxiv.org/abs/2607.02535v3), arXiv:2607.02535v3, 2026.
6. OpenAI, [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L370-L443), preprint, 11 December 2026, Theorem C(i).
7. M. Reid, Young person's guide to canonical singularities, in *Algebraic Geometry, Bowdoin, 1985*, Proc. Sympos. Pure Math. **46**, Part 1 (1987), 345–414.
8. J. Shaffaf, [A solution of the Erdős–Ulam problem on rational distance sets assuming the Bombieri–Lang conjecture](https://arxiv.org/abs/1501.00159), arXiv:1501.00159.
9. T. Tao, [The Erdős–Ulam problem, varieties of general type, and the Bombieri–Lang conjecture](https://terrytao.wordpress.com/2014/12/20/the-erdos-ulam-problem-varieties-of-general-type-and-the-bombieri-lang-conjecture/), 20 December 2014.
