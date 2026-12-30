# Kirszbraun Graphs for the Hexagonal and Square-Octagon Lattices (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A graph is hexagonal-lattice Kirszbraun if and only if a fixed collection of arithmetic ball-intersection conditions, each involving at most six balls, holds. For the square-octagon lattice the corresponding bound is eight. The conditions depend only on the radii and distances between the ball centers and are explicit finite disjunctions of linear tests and congruences. They characterize both nonexpansive extensions and bipartition-preserving homomorphism extensions, including when the target is infinite. The key is a finite-witness theorem for isometric subgraphs of integer lattices. In particular, both properties of a finite target graph are decidable in polynomial time. This answers the joint question posed by Chandgotia, Pak and Tassy in 2018.

## Original question

For nonempty connected simple graphs $G,H$, with the graph distance, $H$ is $G$-Kirszbraun if each $1$-Lipschitz map from any subset of $G$ to $H$ extends to $G$. For bipartite $G,H$ with specified parts, the bipartite version requires every part-preserving $1$-Lipschitz map to extend to a graph homomorphism. [Chandgotia–Pak–Tassy (2019)](https://doi.org/10.1016/j.jctb.2018.11.007) ask in [Section 6.1, p. 9, arXiv v2 (8 April 2018)](https://arxiv.org/pdf/1710.11007v2#page=9):

> It would be interesting to find characterizations for other bipartite domain graphs such as the hexagonal and the square-octahedral lattice.

The question persists in [v3](https://arxiv.org/pdf/1710.11007v3#page=9) and the [authors' manuscript](https://www.math.ucla.edu/~pak/papers/Kirsz.pdf#page=9). The [2017 predecessor, Section 6(1), p. 7](https://arxiv.org/pdf/1710.11007v1#page=7) names the triangular and hexagonal lattices. We solve the combined 2018 question for the honeycomb and the Archimedean $(4.8.8)$ lattice; no triangular-lattice answer or separate faster square-lattice recognition bound is claimed.

## Target-only characterization

Write $B(y,r)=\{z:d_H(y,z)\le r\}$. Take $(m,K)=(3,6)$ for the honeycomb or $(4,8)$ for the square-octagon. For $1\le k\le K$ define a predicate of numerical data $r_i\ge1$ and $d_{ih}\ge0$, all integers, $1\le i<h\le k$.

1. Choose an ordering of labels $0,\ldots,k$ in each of $m$ directions and assign nonnegative integer gaps between consecutive labels. Let $u_{ij}$ be the signed sum from 0 to $i$ in direction $j$, with $u_{0j}=0$. Let $R_i$ and $D_{ih}$ be the sums, over directions, of separating gaps between 0 and $i$, and between $i$ and $h$, respectively. These equal $\|u_i\|_1$ and $\|u_i-u_h\|_1$.
2. With nonnegative integer slack $s_{ih}$ include equations $R_i=r_i$, $D_{ih}-s_{ih}=d_{ih}$. Also choose bits $\sigma_i\in\{0,1\}$ in the honeycomb case and require $u_{i1}+u_{i2}+u_{i3}=\sigma_i$. In the square-octagon case choose $\epsilon_i,\delta_i\in\{0,1\}$ and require $u_{i3}-u_{i1}-u_{i2}=-\epsilon_i$, $u_{i4}-u_{i1}+u_{i2}=-\delta_i$. Every choice gives a fixed integer matrix system $Ax=b$ with $x$ listing gaps and slacks, and $b$ listing data and constants.
3. Put $M$ equal to the maximum of 1 and the absolute values of all square minors of $A$. Enumerate independent column sets $J$ and vectors $z$ on $J^c$ with entries $0,\ldots,M-1$. Put $w=b-A_{J^c}z$. For $J=\varnothing$, accept if $w=0$. Otherwise choose an invertible square row minor $A_{R,J}$, set $t=A_{R,J}^{-1}w_R$, and accept if $A_Jt=w$, every $t_j$ is integral and every $t_j\ge M$.

Call the data admissible if any choice accepts. This consists of fixed affine tests and congruences, since Cramer's rule has fixed denominator; no existential domain search is needed.

**Theorem 1.** For either lattice $G$ and any connected nonempty simple target $H$, the ordinary $G$-Kirszbraun property is equivalent to requiring that for every $k\le K$, $y_1,\ldots,y_k\in H$ and positive integer radii, admissibility of $(r_i,d_H(y_i,y_h))$ implies

$$
\bigcap_{i=1}^{k} B(y_i,r_i)\ne\varnothing.
$$

For bipartite $H$ with nonempty parts $H_0,H_1$, the bipartite property is equivalent to the corresponding assertion for each prescribed root class $a\in\{0,1\}$ with $y_i\in H_{a+r_i\bmod 2}$ and intersection required to meet $H_a$. A one-vertex target is ordinary Kirszbraun but not bipartite Kirszbraun.

## Finite witnesses

**Finite-witness lemma.** For a connected graph $G$ isometrically embedded into the graph lattice $\mathbb Z^m$, it suffices to check one-vertex extensions of $1$-Lipschitz maps on at most $2m$ vertices, even for an infinite target. The analogous part-preserving criterion holds.

**Proof.** Write $\lambda$ for the isometric labels. For a finite failure $(A,b,f)$ choose one minimizing $n=|A|$ and then $\sum_{u\in A}d_G(u,b)$. By hypothesis $n>2m$. No $a\in A$ lies on a geodesic from another $j\in A$ to $b$: a smaller-datum extension omitting $j$ would then satisfy its constraint by the triangle inequality. This is [source Proposition 3.2](https://arxiv.org/pdf/1710.11007v3#page=3).

Choose for each $a\in A$ an actual adjacent step toward $b$ along a geodesic. There are $2m$ signed coordinate directions. Two points $a,j$ choose the same direction, and we may place the one with smaller absolute offset in that coordinate first. If $c$ is the chosen neighbor of $a$, then

$$
d_G(j,c)=d_G(j,a)+1,\qquad d_G(a,b)=d_G(c,b)+1.
$$

No redundancy implies $c\notin A\cup\{b\}$. The smaller-cardinality assertion extends $f|_{A\setminus\{j\}}$ at $c$ with value $h$. Then

$$
d_H(h,f(j))\le d_H(h,f(a))+d_H(f(a),f(j))
 \le 1+d_G(a,j)=d_G(c,j).
$$

Thus it extends the full datum to $c$. Replace $a$ by $c$, retaining $h$ there. The cardinality is unchanged and the sum of distances to $b$ decreases by one; minimality gives extension at $b$. The old $a$-constraint follows from $d_H(f(a),h)\le1$ and the equality for $d_G(a,b)$. Contradiction.

For an arbitrary subset $A$, partition $\lambda(v)-\lambda(b)$ into finitely many orthants, assigning zeros arbitrarily. In each orthant the absolute coordinate vectors form a subset of $\mathbb N^m$ (including zero). There are finitely many componentwise minima: any infinite sequence in $\mathbb N$ has a nondecreasing subsequence, and iterating over coordinates excludes an infinite antichain. Every vector dominates a minimum, by descending the sum of coordinates. Let $F\subset A$ be all the finitely many corresponding vertices. Each $v\in A$ has $v'\in F$ in the same orthant with $d_G(v,b)=d_G(v,v')+d_G(v',b)$. Hence extension of $f|_F$ at $b$ satisfies every constraint of $A$. Empty data extend to any point of the nonempty target. Enumerate the countable complement of $A$ in $G$ and extend successively.

In the bipartite case take the required class for every new vertex. The proof uses only smaller-datum extensions with this class requirement. On the full domain each edge maps to opposite parts at distance at most one, hence to an edge. Conversely a homomorphism is nonexpansive. $\square$

The argument adapts [source Section 3.4](https://arxiv.org/pdf/1710.11007v3#page=5), but uses an actual descending edge rather than a potentially unavailable full coordinate projection. No compactness of target balls is needed.

## Exact lattice labels

**Honeycomb.** Let $S_3=\{u\in\mathbb Z^3:\sum u_i\in\{0,1\}\}$ with edges at $\ell^1$ distance one. The two layers have three neighbors $u+e_i$ and $u-e_i$, respectively. Send the $e_i$ to unit vectors $v_i$ at planar angles $120^\circ$ with sum zero. The kernel is the diagonal line, and an integer difference of strip points has coordinate sum in $\{-1,0,1\}$, whereas the coordinate sum of an integer diagonal vector is divisible by three. Thus the map is injective. The sum-zero layer is the triangular lattice generated by $v_1-v_3,v_2-v_3$ and the other layer is its translate by $v_3$. The displayed adjacency is the honeycomb skeleton.

For two strip vertices, use the required signed coordinate increments, alternating positive then negative if starting in layer zero, negative then positive in layer one. The difference of the counts equals the final minus initial layer, so this is possible and stays inside the strip. Each path step changes one coordinate by one, so the resulting path realizes exactly the $\ell^1$ distance. Sum-zero translations and $u\mapsto e_1-u$ act transitively; the involution swaps the parts.

**Square-octagon.** Truncating the square grid at distance $t=1/(2+\sqrt 2)$ from each original vertex produces equal small edges and linking edges ($\sqrt2t=1-2t$), the $(4.8.8)$ skeleton. Instead consider the arrangement

$$
x=i+\tfrac12,\quad y=j+\tfrac12,\quad x+y=k,\quad x-y=l
\qquad (i,j,k,l\in\mathbb Z).
$$

Each open unit square centered at $(i,j)$ is split into four open triangles by its two diagonals. Their open-side adjacency gives a four-cycle within the square and facing pairs across grid sides, precisely the truncated grid graph. Label each triangle by

$$
(\lfloor x+1/2\rfloor,\lfloor y+1/2\rfloor,\lfloor x+y\rfloor,\lfloor x-y\rfloor)
$$

for any point in its interior. Labels are distinct and exactly

$$
S_4=\{(i,j,i+j-\epsilon,i-j-\delta):
i,j\in\mathbb Z,\ \epsilon,\delta\in\{0,1\}\}.
$$

Every adjacent pair crosses exactly one arrangement line. For two triangles choose interior endpoints so that their joining segment avoids all arrangement crossings; in a bounded window there are finitely many such crossings, and the endpoints vary over open sets. The segment crosses precisely the separating lines, once each, thus gives a walk realizing the $\ell^1$ distance between labels. Integer translations and quarter-turns are transitive and a quarter-turn swaps parts. The east triangle at $(0,0)$ has label zero.

Both isometric embeddings are classical: [Deza–Shtogrin (1996), Theorem 3, p. 1194](https://doi.org/10.1070/RM1996v051n06ABEH003004) gives the square-octagon embedding, and their two 2002 papers give both lattice embeddings, [Discrete Mathematics, Table 1, p. 45](https://doi.org/10.1016/S0012-365X(01)00074-7) and [Izvestiya, p. 453](https://doi.org/10.1070/IM2002v066n03ABEH000385). The strip labels give the arithmetic data explicitly.

## Elimination and proof of Theorem 1

**Elimination lemma.** A fixed integer system $Ax=b$ has a nonnegative integer solution exactly when step 3 accepts.

**Proof.** Acceptance gives the solution with coordinates $t$ on $J$ and $z$ on $J^c$. Conversely take the lexicographically least feasible $x$, which exists by successively minimizing its finitely many coordinates. The columns in $J=\{j:x_j\ge M\}$ must be independent. Otherwise choose a minimal dependent family. A zero singleton column gives a unit integer kernel vector. In all other cases $h+1$ columns have rank $h\ge1$. Express the dependent column by the $h$ independent ones on a nonsingular $h$-row minor; as they span all the columns, the relation holds in all rows. Multiply by the determinant to get an integer kernel vector supported there, with coefficients bounded in absolute value by $M$ (Cramer's rule). Orient its first nonzero coordinate positively. Subtracting preserves nonnegativity since all coordinates with positive subtracted entries are at least $M$, and gives a lexicographically smaller solution. Contradiction. The large columns are independent and the remaining coordinates are in $\{0,\ldots,M-1\}$. Choose those as $z$; the exact solution on $J$ is the one computed by the fixed invertible minor, and passes all tests. The empty $J$ case is included. $\square$

Normalize a root to its label zero. Any datum on domain vertices at positive distances $r_i$ with nonexpansive target map gives step 1 orderings and gaps, step 2 strip equations and nonnegative distance slacks, hence is accepted. Conversely, accepted data give labels in the strip with the exact distances to zero and pair distances dominating target distances. Repeated labels have equal images because target distance zero is forced, so they may be merged; positive radii exclude the root. Thus accepted data are exactly the realizable one-point extension constraints of their arity.

The intersection condition is precisely existence of the root value. In the bipartite case color compatibility follows from the radius parity, and transitive lattice symmetries account for both possible root classes. The finite-witness lemma now yields both equivalences for every subset. A one-vertex ordinary target allows constant extensions, but cannot receive a homomorphism from a graph having an edge. $\square$

## The comparison with usual Helly properties

For $C_4$, every radius-one ball omits a single vertex and all higher-radius balls are full. Both domains have degree three, so a one-point datum imposes at most three distinct nontrivial balls and their intersection is nonempty. The four radius-one balls in $C_4$ are pairwise intersecting with empty total intersection; repeat balls if exactly six or eight are required. Thus the usual $(6,2)$- and $(8,2)$-Helly conditions are not necessary for the new properties. The graph $C_4=O_2$ itself is the hyperoctahedron example of [source Proposition 4.5](https://arxiv.org/pdf/1710.11007v3#page=7).

For the bipartite case use $K_{4,4}$ minus a perfect matching. Same-class distances are at most two and cross-class distances at most three. For either prescribed root class, all positive even radii and odd radii at least three impose no restriction on that class. At most three radius-one constraints each exclude one of its four members. There is always a root value, whereas the four radius-one neighborhoods of vertices in one class, restricted to the other, are pairwise intersecting with empty total intersection. This disproves necessity of the bipartite ordinary Helly bounds.

## Polynomial finite-target recognition

For $N$ target vertices let the diameter be $D$. Balls of radius at least $D$ are full and can be dropped; admissibility is inherited by subdata since it describes realizability. Hence a failed datum, if any, has at most $K$ entries and radii $1,\ldots,D-1$. When $D\le1$ there is no obstruction (except the bipartite singleton separately excluded). Otherwise enumerate $O((ND)^K)$ ordered choices. Compute all distances in $O(N^3)$ operations. Each fixed finite arithmetic predicate takes a constant number of operations on $O(\log N)$-bit inputs; scan all $N$ vertices for a common point in the required class, costing $O(Nk)$. Since $D\le N-1$, recognition uses $O(N^{2K+1})$ arithmetic operations, with a polylogarithmic factor in bit complexity. The exponents are $13$ and $17$; the fixed constants may be large. Neither a sharp time bound nor the optimal arity is asserted.

## Related Work

The classical embeddings are credited above; see also [Eppstein (2005)](https://arxiv.org/abs/cs/0402028) on lattice dimension. The finite-witness theorem adapts the source's full-grid mechanism, and the variable elimination uses elementary fixed-matrix integer-cone theory. The additional result is the intrinsic finite-type characterization of both named domains.

Later work on integer-valued height functions ([Krieger–Menz–Tassy (2020)](https://arxiv.org/abs/1910.01042), [Chandgotia–Peled–Sheffield–Tassy (2021)](https://arxiv.org/abs/1810.10124)), Borel maps into grids with the sup metric ([Bernshteyn–Yu (2026)](https://arxiv.org/abs/2407.19785)), and cubical homshift cohomology and box extension ([Chandgotia et al. (2026)](https://arxiv.org/abs/2510.11969)) has different domain or target conditions. The last paper refers to Section 8 of [Kinjal Dey's 2026 thesis](http://dr.iiserpune.ac.in:8080/xmlui/handle/123456789/11116) for a presentation of earlier tiling extension results; that thesis section was unavailable for comparison. No absolute priority is asserted beyond the literature examined.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

Two independent OpenAI Dot reviewers checked the original question, the mathematical arguments, the relevant prior work and the stated scope. The second review was blinded to the first review's verdict.
