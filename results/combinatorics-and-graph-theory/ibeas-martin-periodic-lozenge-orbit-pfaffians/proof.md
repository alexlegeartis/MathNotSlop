# Counting periodic lozenge tilings modulo translations and half-turns (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

The weighted generating functions of doubly periodic lozenge tilings modulo translations, and modulo translations together with half-turns, admit exact polynomial-time algorithms in the number of cells of the period lattice. The translation terms follow by enlarging the period lattice. For a half-turn, the toroidal honeycomb graph descends to a planar matching graph on the quotient sphere, with at most four exceptional edges. This gives a finite weighted Burnside formula using at most sixteen planar dimer polynomials for each half-turn, answering the linked enumeration questions posed by Ibeas Martín in 2010.

## Original question
In the triangular lattice $\Lambda_0=\mathbb Zu+\mathbb Zv$, where $u=(1,0)$ and $v=(1/2,\sqrt3/2)$, fix a rank-two sublattice $\Lambda$ specified by a nonsingular integer basis matrix $B$. Write $G=\Lambda_0/\Lambda$ and $N=|\det B|$. Following Ibeas Martín [Ibeas Martín (2010)](https://arxiv.org/abs/1002.2555) (Definition 1), a $\Lambda$-periodic lozenge tiling is a $\Lambda$-periodic map $\tau:\Lambda_0\to\{L,D,R\}$ for which
$$
 F_\tau(x)=x+d_{\tau(x)},\qquad d_L=v-u,\quad d_D=0,\quad d_R=v
$$
is bijective. Its type $(l,d,r)$ records the three orientation counts on $G$, so $l+d+r=N$. Its weight is $L^lD^dR^r$, using the orientation letters also as formal variables. Let $Z_\Lambda$ be the sum of these weights over all tilings.

Section 5 of [Ibeas Martín (2010)](https://arxiv.org/abs/1002.2555) defines $Z_{1,\Lambda}$ by counting each translation class once, and $Z_{2,\Lambda}$ by also identifying each class with its type-preserving half-turn
$$
 I(F)(x)=-F^{-1}(-x).
$$
The boundary types are handled by necklace formulas. On pp. 15–16 the author states that he is unable to compute the two generating functions efficiently for interior types and suggests using the Hafnian–Pfaffian method. We provide exact weighted algorithms for all lattices and all types.

## The orbit formulas
For each $t\in G$, set $o_t=\operatorname{ord}_G(t)$ (including $o_0=1$) and $\Lambda_t=\Lambda+\mathbb Zt$, using any representative of $t$. Put
$$
 T_t(L,D,R)=Z_{\Lambda_t}(L^{o_t},D^{o_t},R^{o_t}).
$$
Define an undirected multigraph $Q_t$ on $G$: for each orientation $A\in\{L,D,R\}$ and each unordered pair of distinct elements $x,y$ with $x+y=t-d_A$ in $G$, insert an edge of weight $A^2$. Distinct labels are retained even when shifts coincide. At each $x$ with $2x=t-d_A$ insert instead a labelled single-vertex option $(x,A)$, of weight $A$, which we call a monomer. Denote the collection of monomers by $E_t^0$.

For a subset $J\subseteq E_t^0$ let $X(J)$ be its set of incident vertices. Write $M(H)$ for the weighted perfect-matching polynomial of a graph $H$, with $M(\varnothing)=1$. Define
$$
 H_t(L,D,R)=\sum_{\substack{J\subseteq E_t^0\\|X(J)|=|J|}}
 \left(\prod_{(x,A)\in J}A\right)M(Q_t-X(J)).
$$

**Theorem.**
For every sublattice $\Lambda$,
$$
 \boxed{\begin{aligned}
 Z_{1,\Lambda}&=\frac1N\sum_{t\in G}T_t,\\
 Z_{2,\Lambda}&=\frac1{2N}\sum_{t\in G}(T_t+H_t).
 \end{aligned}}
$$
Every $Q_t$ is planar and $|E_t^0|\le4$. Both complete polynomials are computable exactly in deterministic time polynomial in $N$ and the bit length of $B$.


## Weighted Burnside counting
The honeycomb graph $\Gamma_\Lambda$ on the geometric torus $\mathbb R^2/\Lambda$ has up- and down-triangle vertices $U_x,D_x$ for $x\in G$, with one labelled edge $e_{x,A}$ from $U_x$ to $D_{x+d_A}$ for every $x,A$. A tiling corresponds to the perfect matching consisting of the edges $e_{x,\tau(x)}$. Conversely, any such matching induces a permutation of the cosets and a translation bijection on each individual coset, so the lifted map is bijective. This correspondence preserves the weights.

A shift $S_s$ sends $e_{x,A}$ to $e_{x+s,A}$ and acts on lifted maps by $F(x)\mapsto s+F(x-s)$. The half-turn sends $e_{x,A}$ to $e_{-x-d_A,A}$: if $F(x)=x+d_A$, then $I(F)(-x-d_A)=-x$. Thus $I^2=1$ and $IS_sI=S_{-s}$. The group $G\rtimes\{1,I\}$ acts, possibly with a kernel, and its orbits are exactly the second quotient from the source. Its elements outside $G$ are $R_t=S_tI$, which send
$$
 e_{x,A}\longmapsto e_{t-x-d_A,A}.
$$
All these transformations preserve weight.

Weighted Burnside counting applies since an orbit of size $m$ contributes its common weight times $m(|G'|/m)=|G'|$ to the sum of fixed-element weights for a group $G'$. For translations this gives the first average, and for the semidirect product the second, once we identify the fixed-weight polynomials.

A tiling fixed by $S_t$ is precisely a $\Lambda_t$-periodic tiling. Each coset of $\Lambda_t$ in $\Lambda_0$ has $o_t$ preimages in $G$. Consequently each orientation count is multiplied by $o_t$, so the fixed-weight sum is exactly $T_t$.

## Half-turns and planar matchings
The vertex orbits under $R_t$ are the pairs $\{U_x,D_{t-x}\}$, indexed by $x\in G$. An edge $e_{x,A}$ is sent to $e_{y,A}$ with $y=t-x-d_A$. There are two possibilities.

- If $x\ne y$, these are distinct disjoint edges; together they cover both vertices of each of the two vertex orbits $x,y$. The orbit corresponds to the ordinary edge of $Q_t$ with weight $A^2$.
- If $x=y$, the edge is fixed and its endpoints are exchanged. It covers both vertices of a single orbit, and corresponds to the monomer $(x,A)$ of weight $A$.

Thus an invariant matching is specified by monomers at distinct vertices and an ordinary perfect matching of the remaining graph. The lifting is unique and covers each original vertex exactly once. Its weighted sum is $H_t$.

It remains to show why the ordinary quotient graph is planar and why there are uniformly few monomers. Use the actual geometric torus $T=\mathbb R^2/\Lambda$. Draw honeycomb edges as segments between the centroids of adjacent triangles. Their interiors are pairwise disjoint, and the drawing descends to an embedded multigraph on $T$: each edge has length $\sqrt3/3<1$, the length of the shortest nonzero triangular-lattice translation. The two centroid types lie in different cosets of $\Lambda_0$.

Under the right-most-vertex labelling of the triangles, the centroid offsets are
$$
 c_U=(v-2u)/3,\qquad c_D=(-u-v)/3.
$$
Their sum is $-u$. The geometric map $z\mapsto t-u-z$ therefore induces a torus involution $r_t$ taking $U_x$ to $D_{t-x}$ and realizing $R_t$ on edges. It preserves orientation and has exactly four fixed points, since multiplication by $2$ on the torus has a kernel of size $4$.

The quotient surface $T/r_t$ is a sphere. Away from the four fixed points it is an ordinary two-sheeted covering, and near each fixed point the quotient of a disk by the half-turn is a disk. Removing four invariant small disks upstairs and their images downstairs yields
$$
 \chi(T)-4=2\bigl(\chi(T/r_t)-4\bigr).
$$
Thus $\chi(T/r_t)=2$, and the compact connected orientable quotient surface is a sphere.

No vertex lies at a branch point because the involution swaps the two triangle types. If the interior of an edge meets a fixed point, the reflected edge has the same point in its interior, and hence is the same embedded edge. Conversely, a fixed edge with exchanged endpoints has its midpoint fixed. Distinct fixed edges have distinct midpoints. This proves $|E_t^0|\le4$.

Every nonfixed edge orbit projects to one arc whose interior is embedded and disjoint from all other edge-orbit interiors. Indeed, any equality of projected points means the lifts coincide or are exchanged by the involution. Its endpoints are distinct vertex orbits, by the explicit formula for $y$. Ignoring the fixed-edge half-arcs therefore gives exactly the planar embedded multigraph $Q_t$. Deleting the chosen monomer vertices preserves planarity.

## Exact complexity
The graph $Q_t$ has $N$ vertices and at most $3N/2$ ordinary edges. It can be constructed by enumerating the pairs $(x,A)$ and retaining each unordered pair once per label. Smith normal form of $B$ gives a finite-group representation of $G$, in which the orders and enlarged lattices $\Lambda_t$ can also be found by integer normal-form computations. These operations have polynomial bit complexity in the lattice input and $N$.

There are at most $16$ monomer subsets for each $t$. For each surviving subset, the weighted Kasteleyn theorem [Kasteleyn (1961)](https://doi.org/10.1016/0031-8914(61)90063-5), [Kasteleyn (1963)](https://doi.org/10.1063/1.1703953) evaluates the ordinary planar perfect-matching polynomial by a Pfaffian. A disconnected graph is handled componentwise. Parallel edges can be retained; alternatively replace each edge $uv$ of weight $w$ by a separate path $u-a-b-v$ with fresh internal vertices and edge weights $w,1,1$. Either its middle edge is selected or both outer edges are selected. This is a weight-preserving bijection and preserves planarity and linear size.

A Pfaffian orientation is constructible from a planar embedding and a dual-tree face-parity orientation. At positive integer weights, the nonnegative matching count is the integer square root of the skew adjacency determinant; this removes the arbitrary overall Pfaffian sign. For $T_t$, use the four toroidal Pfaffians (or determinants) from [Ibeas Martín (2010)](https://arxiv.org/abs/1002.2555) (Theorem 4), based on the genus-one formula [Tesler (2000)](https://doi.org/10.1006/jctb.1999.1941). The ordinary graph always has a reference matching with one constant orientation; the general surface formula also applies after the edge-subdivision replacement if needed.

Both polynomials $T_t,H_t$ are homogeneous of degree $N$. Set $R=1$, evaluate at all positive integer pairs $(L,D)$ in $\{1,\ldots,N+1\}^2$, and interpolate. The exponent of $R$ is then uniquely determined by the other two. All weights have polynomial bit length in $N$, and the lifted matching count at any grid point is at most $3^N(N+1)^N$. Standard exact determinant arithmetic and rational interpolation have polynomial bit complexity at these sizes. There are $N$ group elements, a constant number of dimer evaluations per element per grid point, and $(N+1)^2$ grid points. This proves the claimed complexity and the orbit formulas.

## Related work and scope
The ordinary toroidal evaluation from [Ibeas Martín (2010)](https://arxiv.org/abs/1002.2555) (Theorem 4) and the boundary-type necklace calculations in Section 5 are prior results. The translation average itself is a direct application of Burnside counting and that ordinary evaluation.

Kuperberg [Kuperberg (1994)](https://arxiv.org/abs/math/9410224) (Section 4, Lemma 4.1) already gives the general invariant-matching-to-modified-quotient bijection, treating reversed edges by a bachelorhood vertex. Section 5 of his paper covers weighted enumeration, and Ibeas Martín explicitly suggests this method. Kuperberg also gives an example where a planar graph has a nonplanar quotient. In the present setting the geometric half-turn of the torus instead gives a sphere; the four branch points bound the number of exceptional reversed edges. These facts allow the complete weighted orbit calculation for arbitrary period lattices without introducing a potentially nonplanar common bachelorhood vertex. Kuperberg's later work [Kuperberg (1998)](https://arxiv.org/abs/math/9810091) treats the distinct antipodal sphere quotient. Cimasoni and Kassel [Cimasoni–Kassel (2023)](https://doi.org/10.5802/alco.258) (Section 4.2) study ordinary dimer partition functions and free graph coverings, rather than invariant matchings on this branched quotient.

The same author's subsequent work [Ibeas Martín (2012)](https://arxiv.org/abs/1206.5178) concerns the Newton polygon of a bipartite toroidal graph. Dramburg and Gasanova [Dramburg–Gasanova (2024)](https://doi.org/10.1016/j.jpaa.2024.107760), [Dramburg–Gasanova (2026)](https://doi.org/10.1007/s00209-026-04020-9) study periodic tiling types and mutations; their 2026 Construction 5.20 reproduces the type-preserving inverse-negation, and Corollary 5.21 proves self-duality of mutation lattices. Jiang and Hou [Jiang–Hou (2026)](https://arxiv.org/abs/2611.00154) (Appendices A and C) count ordinary rectangular-torus slope multiplicities and translation classes of selected minimizing spin configurations. Those results are different from the two arbitrary-lattice weighted orbit polynomials considered here.

The efficiency assertion is polynomial in the period-cell count $N$, not solely in $\log N$. No product formula is asserted, and the separate closed-form question of Section 3 of the 2010 paper is not addressed.

## AI Usage

OpenAI Dot developed the construction, proof, and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof, and related literature.
