# A Finite Cycle Criterion for Subtilings of Polyomino Strips (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every finite polyomino library and fixed strip height, the least width beyond which every tiling can be rearranged into two nonempty rectangular tilings is computable, with infinity allowed. For translations, finiteness is equivalent to equality of the cones of tile-count vectors of all simple cycles and of the simple cycles through the empty boundary state in a finite strip graph. A support-preserving cycle deletion bounds the indecomposable widths. Every rectangular library has a finite threshold, even if tiles must retain their original rows. This resolves the rectangular case left open by Turner.

## Question and conventions

Fix a positive integer height $n$ and a finite polyomino library $L$ up to translation. A subtiling rearranges the same tile multiset of an $n\times m$ rectangle into two height-$n$ rectangles of positive widths $m_1,m_2$ with $m_1+m_2=m$. It need not be a cut in the given placement. Turner [(2016, v1)](https://arxiv.org/abs/1602.05784v1) asks:

> Given a finite set of polyominoes $L$, find $\beta_n(L)$
>
> [Turner (2016), Question 1, p. 1 of arXiv v1.](https://arxiv.org/pdf/1602.05784v1#page=1)

The source defines $\beta_n(L)$ as the least natural threshold such that every tiling with $m\geq\beta_n(L)$ admits a subpacking, with infinity for arbitrarily large failures.

In the final version [Turner 2016, v3, Definition 1.2, p. 2](https://arxiv.org/abs/1602.05784v3), the convention becomes $m>\beta_n(L)$, with $\beta_n^R(L)$ defined analogously for independently rotatable copies. It asks for which $L$ and $n$ the thresholds are finite. The conclusion asks

> if there exists a set of rectangular polyominoes $L$ that are not (strongly or otherwise) $n$-Noetherian.
>
> [Turner (2016), Section 6, p. 15 of arXiv v3.](https://arxiv.org/pdf/1602.05784v3#page=15)

Strongly $n$-Noetherian means finite threshold with translations only. The same question appears on p. 13 of v1 (also allowing rotations and reflections). We use the final strict convention.

## The count monoid and the strip graph

Write $L=\{P_1,\ldots,P_d\}$ and $a_i=|P_i|$ for the number of cells of type $i$. Initially allow translations only. Placements can be taken on the integral grid. A generic horizontal line avoiding tile-boundary levels intersects each tile in intervals of integral lengths, and all these intervals partition the horizontal segment of the rectangle. Anchoring the rectangle at the origin makes all interval endpoints integral. A line through each tile's interior thus shows that its horizontal translation is integral; vertical lines show the same for vertical translations. This also covers holes, since each component interval is a run of whole unit cells.

Let $S\subseteq\mathbb N_0^d$ be the set of tile-multiplicity vectors of all height-$n$ rectangular tilings, together with $0$ for the empty rectangle. Juxtaposition makes $S$ an additive monoid. The additive width
$$
 \lambda(s)=\frac{1}{n}\sum_{i=1}^d a_i s_i
$$
is a positive integer for every nonzero $s\in S$. A tiling with vector $s$ admits a subtiling exactly when $s=u+v$ for nonzero $u,v\in S$. Thus failures correspond to atoms (nonzero indecomposable elements). Induction on width decomposes every nonzero vector into atoms. Since all tile areas are positive, bounded-width vectors are finite in number. Hence finite generation of $S$, finiteness of atoms, and $\beta_n(L)<\infty$ are equivalent. If atoms exist and the threshold is finite, $\beta_n(L)$ is precisely the largest atom width. Turner's Proposition 3.1 gives the equivalent monomial-ring criterion [Turner 2016, v3](https://arxiv.org/abs/1602.05784v3).

Let $U$ be the maximum tile width. If the library is empty or no tile fits the strip, no positive tiling exists, and the threshold is the least allowed natural number. Otherwise build the following finite directed graph, allowing parallel edges. At the start of column $x$, a state $u$ records the cells in columns $x,\ldots,x+U-2$ already occupied by tiles whose leftmost column is before $x$. These are subsets of $n(U-1)$ possible cells, and the empty state is $o$ (the only state if $U=1$).

An edge $e:u\to v$ chooses tiles with leftmost column $x$, lying within the $n$ rows, disjoint from one another and the old occupancy, and together with $u$ filling column $x$. Delete this column and shift the remaining occupied cells left by one to get $v$. At most $n$ tiles start, since each meets column $x$; the choices are finite, with different choices kept as distinct edges. Give $e$ a vector $w(e)\in\mathbb N_0^d$ counting the newly placed tiles; walk weights add edge weights.

An $o$-to-$o$ walk of length $m$ tiles the $n\times m$ rectangle without gaps, overlap or overhang. Conversely, scanning a tiling places each tile at its unique leftmost column and gives such a walk. Thus $S$ is precisely the set of rooted closed-walk weights. Each edge satisfies
$$
 \sum_i a_i w(e)_i+|u|=n+|v|
$$
by counting occupied cells before and after the full column is removed. Around any directed cycle $c$ the occupancies cancel:
$$
 \sum_i a_i w(c)_i=n|c|. \tag{1}
$$
Here $|c|$ is its length; in particular each nonempty cycle has nonzero weight, even if it is not itself a rooted walk.

Keep only the strongly connected component $H$ containing $o$, since every rooted closed walk stays in it. Put $V=|V(H)|$ and $E=|E(H)|$, counting parallel edges separately. Let $\mathcal C$ be the finite set of directed simple cycles in $H$, including loops and identifying cyclic shifts, and let $\mathcal C_o$ be those containing $o$. Each has length at most $V$; one containing $o$ is itself a tiling walk when started at $o$.

## Exact cycle-cone criterion

For a finite vector set $A$, let $\operatorname{pos}(A)$ be its nonnegative real span, with $\operatorname{pos}(\varnothing)=\{0\}$. Define
$$
 K=\operatorname{pos}\{w(c):c\in\mathcal C\},\qquad
 K_o=\operatorname{pos}\{w(c):c\in\mathcal C_o\}.
$$
**Theorem 1.** For translations, $\beta_n(L)<\infty$ if and only if $K=K_o$. In the finite case the exact threshold can be computed by rational linear feasibility and finite enumeration.

First,
$$
 \overline{\operatorname{pos}(S)}=K. \tag{2}
$$
Every closed walk decomposes, as an edge multiset, into directed simple cycles by recursively cutting at repeated vertices. Hence $S\subseteq K$, and $K$ is closed because it is finitely generated. Conversely, take a simple cycle $c$ and a vertex $z$ on it. Fixed directed paths from $o$ to $z$ and from $z$ to $o$, with $k$ repetitions of $c$ between them, give rooted closed walks of weights $s_k=s_0+kw(c)$. Taking the limit of $s_k/k$ proves (2).

If $\beta_n(L)$ is finite then $S$ is finitely generated and its cone is closed, hence equals $K$. Each extremal ray $R$ of this pointed cone contains nonzero $s\in S$. Decompose its rooted walk into simple cycles. Their nonzero weights (1) all lie on $R$ by extremality; one cycle uses the first edge and hence contains $o$. Thus every extremal ray is generated in $K_o$, giving equality. If $K=\{0\}$, (1) excludes nonempty cycles.

Conversely, if $K=K_o$, each $c\in\mathcal C$ has a representation
$$
 w(c)=\sum_{b\in\mathcal C_o} r_{c,b}w(b),
 \quad r_{c,b}\in\mathbb Q_{\geq0}. \tag{3}
$$
A representation of minimal positive support has linearly independent integral column vectors, since otherwise a dependence eliminates a coefficient. Its coefficients are rational. Clear denominators by $D_c\geq1$ to realize $D_c w(c)\in S\setminus\{0\}$ by juxtaposing root cycles. Any such $D_c$ suffices.

Decompose the edges of a nonempty rooted closed walk $W_0$ into simple cycle occurrences. For each distinct used edge, mark one occurrence of a cycle containing it. At most $E$ occurrences are marked, and together they contain every used edge. If there are $D_c$ unmarked copies of a particular $c$, remove exactly $D_c$ of them. The remaining multiset has the same edge support as $W_0$ and is balanced at each vertex, since whole cycles were removed. The support is nonempty, connected as an undirected graph on its used vertices, and contains $o$. The directed Euler circuit theorem therefore realizes the remaining multiset by a nonempty closed walk $W_1$ starting at $o$. This gives
$$
 w(W_0)=w(W_1)+D_c w(c),\quad
 w(W_1),D_c w(c)\in S\setminus\{0\}.
$$
Preserving the edge support is essential: otherwise removal of even a closed part could disconnect the remaining edges. No cut in the original tiling is assumed.

An atom cannot permit this deletion. Its walk decomposition contains at most $E$ marked occurrences and at most $D_c-1$ unmarked occurrences of each $c$. Since every simple cycle has length at most $V$, its width is at most
$$
 B=V\left(E+\sum_{c\in\mathcal C}(D_c-1)\right). \tag{4}
$$
Thus all atoms have bounded width, proving sufficiency.

For exact computation enumerate the cycle sets, test (3), and if feasible enumerate all rooted closed-walk weights of lengths $1,\ldots,B$. A recorded vector is an atom exactly when it is not a sum of two nonzero recorded vectors, since any summands have smaller widths. The largest atom width is the exact threshold. If the cones differ, return infinity. If no positive tiling exists, use the least allowed natural number (the positive-natural threshold bound is then $\max(1,B)$). The earliest nonstrict convention uses one plus the largest bad positive width, or the least allowed threshold if none exists.

## All rectangular libraries

**Theorem 2.** Every finite library of rectangular polyominoes is strongly $n$-Noetherian for every positive integer $n$. In fact, sufficiently wide tilings admit a subtiling using horizontal translations alone, so that each tile retains its original set of rows.

Let $b_i$ be the width of brick $P_i$, and $W=\operatorname{lcm}(b_1,\ldots,b_d)$ (take $W=1$ for an empty library). A unit column of a rectangular-brick tiling has a vertical stack partitioning the $n$ rows into consecutive tile bands. Each stack is realizable at width $W$ by placing $W/b_i$ identical bricks side by side in every band of type $i$. For a width-$m$ tiling with count vector $s$, let $t_j$ be the width-$W$ stack tiling vector from column $j$. Counting each width-$b_i$ brick in its $b_i$ columns gives
$$
 Ws=\sum_{j=1}^m t_j. \tag{5}
$$
This holds even in refined coordinates $(i,I)$ recording a tile's type and row interval. As the finitely many stack vectors are actual tiling weights, the cone of $S$ is closed, hence is $K$ by (2). The extreme-ray argument in Theorem 1 gives $K=K_o$ also for the refined graph. A decomposition of refined weights can be realized by horizontal translations alone.

For a uniform choice $D_c=W$, let $x_{i,I}$ count starts of type $i$ in interval $I$ around a simple cycle $c$ of the refined graph. In each row, the old occupied cell count plus the sum of widths of starting bricks meeting that row equals one plus the shifted occupied cell count. Telescoping gives
$$
 \sum_{i,I\,:\,r\in I} b_i x_{i,I}=|c|,
 \qquad r=1,\ldots,n. \tag{6}
$$
For any integral nonnegative $x$ of common row load $m$, use $b_i x_{i,I}$ copies of arc $j\to k$ for each type $i$ in $I=\{j+1,\ldots,k\}$. Equal adjacent loads give flow conservation at internal vertices of this acyclic graph on $0,\ldots,n$, and the source $0$ and sink $n$ have flow $m$. Follow positive arcs from $0$ to $n$, remove a unit path, and repeat. Conservation and acyclicity leave exactly $m$ paths and no residual edges.

Each path is a complete stack, realizable at width $W$. In the juxtaposition of these stacks, the arc of type $(i,I)$ appears $b_i x_{i,I}$ times, producing $W x_{i,I}$ copies. Hence $Wx$ is realizable with the specified rows. Applied to (6), this proves $Ww(c)\in S$ with refined labels, so (4) gives
$$
 B=V\bigl(E+(W-1)|\mathcal C|\bigr) \tag{7}
$$
as an atom bound even for horizontal-only rearrangements.

Turner's condition of $n$-representability  [Turner 2016, v3, Definition 3.5 and Theorem 3.6](https://arxiv.org/abs/1602.05784v3) requires every balanced integral row-count vector itself to be realizable with its specified rows. We prove that the multiple $Wx$ is always realizable; the dilation is sufficient for cycle deletion. In particular his non-$5$-representable library of Example 4.2 is strongly $5$-Noetherian, answering the question after Corollary 4.6 in the final version.

## Independent rotations and reflections

Initial tilings use only $L$, whereas rearrangements may use additional orientations. Arbitrary angular rotations add no other orientations: pieces sharing a positive-length edge segment have the same unordered perpendicular edge directions. Generic polygonal paths inside the rectangle avoid all boundary vertices and subdivision endpoints, so this adjacency graph is connected. Some piece shares a positive-length rectangle-side segment. Thus all pieces are aligned with the rectangle; quarter-turns, and reflections if allowed, suffice, and lattice placement applies.

Let $\Gamma$ be the finite group of authorized orientation changes: the four-way rotation group for the final source, the square dihedral group for rotations and reflections, or the trivial group for translations. Partition the orientation closure $L^+=\Gamma L$ (modulo translation) into $\Gamma$-orbits. Give all types in each orbit the same weight coordinate. Build separate strip graphs for the original $L$ and for $L^+$. Their rooted-walk weight sets are $S_0\subseteq S_1\subseteq\mathbb N_0^r$, where $r$ is the number of orbits and $a_i$ now denotes the area in orbit $i$. Since each copy can be transformed independently, an initial weight $s\in S_0$ admits a subtiling precisely when $s=u+v$ for nonzero $u,v\in S_1$: pair the input and output copies of each orbit arbitrarily. Thus
$$
 \mathcal B=\{s\in S_0:s\ne0,\
 \nexists\,u,v\in S_1\setminus\{0\},\ s=u+v\} \tag{8}
$$
is exactly the set of bad vectors. When the library is orientation-closed, $S_0=S_1$ and Theorem 1 applies with orbit weights.

**Theorem 3.** For arbitrary finite libraries the exact threshold allowing independent rotations is computable, with infinity as a possible output. The same holds for rotations and reflections.

For each of the finite weighted directed graphs above, the rooted closed-walk weight set is effectively definable in Presburger arithmetic, the first-order theory of nonnegative integers with addition, order and constants. Enumerate the nonempty edge subsets $F$ with connected underlying undirected graph on their used vertices and containing the root. Give each $e\in F$ an integer multiplicity $k_e\geq1$, and put $k_e=0$ outside $F$. Impose the flow-balance equations
$$
 \sum_{e:\,e\ \mathrm{enters}\ z}k_e
 =\sum_{e:\,e\ \mathrm{leaves}\ z}k_e
$$
at all vertices $z$, and the linear weight equations $s_i=\sum_e k_e w(e)_i$. Any solution gives a balanced connected multigraph of these edges, hence a rooted Euler circuit. Conversely a nonempty rooted closed walk gives exactly such a support and multiplicities. The finite disjunction of the resulting existential formulas, together with $s=0$, defines exactly the weight set.

Formula (8) is therefore Presburger-definable by these weight-set formulas and negation. The desired threshold is finite exactly when the sentence
$$
 \exists B\in\mathbb N_0\ \forall s\in\mathbb N_0^r
 \left(s\in\mathcal B\ \Longrightarrow\
 \sum_i a_i s_i\leq nB\right) \tag{9}
$$
is true. Decide this sentence by Presburger arithmetic. If false, the bad widths are unbounded and the threshold is infinity. If true, test $B=0,1,\ldots$ until the universal inequality holds, starting at one for the positive-natural convention. Termination follows from (9), and the first successful $B$ is the exact strict threshold. The translation case also allows (9), but Theorem 1 supplies the cycle criterion and bound.

## Related Work

The source [Turner 2016, v1](https://arxiv.org/abs/1602.05784v1); [Turner 2016, v3](https://arxiv.org/abs/1602.05784v3) gives the monomial-ring criterion (Proposition 3.1), sufficient conditions by invariant theory (Theorem 3.6), and restricted rectangular families (Corollary 4.6). Its Example 4.2 leaves a non-$5$-representable library's strong Noetherian status unknown; our saturation removes the representability assumption.

Merlini, Sprugnoli and Verri [(2000), Theorem 2.6 and Section 3](https://doi.org/10.1016/S0304-3975(98)00204-7) construct strip automata with the same initial and final state and an alphabet of oriented pieces, tracking type counts. Barequet, Golomb and Klarner [(2017), Theorem 14.6.2](https://www.csun.edu/ ctoth/Handbook/chap14.pdf) give a general strip automaton. Finite generation of a submonoid whose cone is spanned by finitely many of its own points is classical: Derksen [(2002), Lemma 6.2](https://doi.org/10.1112/S0024609301008773) proves it algebraically; see also Díaz-Ramírez et al. [Díaz-Ramírez et al. 2022, Section 2](https://doi.org/10.1007/s11587-022-00693-6) for the extremal-ray principle in the same-cone setting. Mere threshold decidability follows via semilinear languages and Presburger arithmetic [Parikh 1966](https://doi.org/10.1145/321356.321364); [Ginsburg–Spanier 1966](https://doi.org/10.2140/pjm.1966.16.285). The additional ingredients here are identification of attainable extremal rays by root cycles, support-preserving deletion yielding (4), and all-rectangular saturation.

Farrán et al. [(2025), Theorem 8](https://arxiv.org/abs/2510.13612v1) use automata for a property of already affine finite-gap semigroups; Gajdzica, Visser and Zakarczemny [(2026), Theorems 1.5–1.6](https://doi.org/10.1007/s00026-026-00826-w) count block partitions of height-two rectangles, a different problem. Work on fault-free tilings [Fault-Free Tilings 2026](https://github.com/platinum-1768-3/FaultFree-Tiling/blob/e3cfe6c2e6789035f4b3754ddde40b515754de01/faultfree_tiling_paper/faultfree_tiling_paper_en.tex) concerns existence of placements without faults for a single rectangular type, not arbitrary multiset rearrangement. We do not claim new complexity results, the two-direction fault variant, or unbounded-height plane tileability.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers
An independent OpenAI Dot reviewer checked the original formulations, mathematical arguments, relevant prior work and stated scope.

## References

- [Jacob Turner, *On Subpackings of Polyomino Packings*, arXiv:1602.05784v1, 2016.](https://arxiv.org/abs/1602.05784v1)
- [Jacob Turner, *On Subtilings of Polyomino Tilings*, arXiv:1602.05784v3, 2016.](https://arxiv.org/abs/1602.05784v3)
- [D. Merlini, R. Sprugnoli and M. C. Verri, *Strip tiling and regular grammars*, Theoretical Computer Science 242 (2000), 109–124.](https://doi.org/10.1016/S0304-3975(98)00204-7)
- [G. Barequet, S. W. Golomb and D. A. Klarner, *Polyominoes*, in Handbook of Discrete and Computational Geometry, 3rd ed., CRC Press, 2017, Chapter 14, pp. 359–380.](https://www.csun.edu/~ctoth/Handbook/chap14.pdf)
- [H. Derksen, *Restrictions of algebraic group representations to finite subgroups*, Bull. London Math. Soc. 34 (2002), 165–173.](https://doi.org/10.1112/S0024609301008773)
- [J. D. Díaz-Ramírez, J. I. García-García, D. Marín-Aragón and A. Vigneron-Tenorio, *Characterizing affine $\mathcal C$-semigroups*, Ricerche di Matematica 71 (2022), 283–296.](https://doi.org/10.1007/s11587-022-00693-6)
- [R. Parikh, *On context-free languages*, J. ACM 13(4) (1966), 570–581.](https://doi.org/10.1145/321356.321364)
- [S. Ginsburg and E. H. Spanier, *Semigroups, Presburger formulas, and languages*, Pacific J. Math. 16(2) (1966), 285–296.](https://doi.org/10.2140/pjm.1966.16.285)
- [J. I. Farrán, J. C. Rosales, R. Tapia-Ramos and A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state automata*, arXiv:2510.13612v1, 2025.](https://arxiv.org/abs/2510.13612v1)
- [K. Gajdzica, R. Visser and M. Zakarczemny, *Rectangle Partitions Generalizing Integer Partitions*, Annals of Combinatorics, 2026.](https://doi.org/10.1007/s00026-026-00826-w)
- [platinum-1768-3, *Fault-Free Tilings of Rectangles by Rectangular Bricks: A Self-Contained Proof of Graham's Theorem and Its Formalization in Lean 4*, 26 December 2026.](https://github.com/platinum-1768-3/FaultFree-Tiling/blob/e3cfe6c2e6789035f4b3754ddde40b515754de01/faultfree_tiling_paper/faultfree_tiling_paper_en.tex)
