# Fair Vertex-to-Vertex Tilings by Incongruent Pentagons (2016)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

A polygonal tiling is *fair* if its tiles have equal area and equal perimeter. It is *vertex-to-vertex* if no tile vertex lies in the relative interior of another tile’s edge. [Frettlöh’s 2016 table, §3](https://arxiv.org/pdf/1603.09132v1#page=4), leaves the fair vertex-to-vertex pentagon case open. Frettlöh and Richter ask:

> Are there fair vertex-to-vertex tilings by incongruent convex quadrangles (or pentagons)?
>
> [Frettlöh and Richter (2022), p. 2](https://arxiv.org/pdf/2202.01674v1#page=2); [journal version (2025), p. 13](https://doi.org/10.55016/ojs/cdm.v20i1.74719).

**Theorem.** There is a vertex-to-vertex tiling of the Euclidean plane by pairwise incongruent strictly convex pentagons, each of area $4$ and perimeter $7+\sqrt{34}$. It can be made arbitrarily close, in uniform vertex displacement, to the periodic tiling described below.

This answers the pentagon case, not the separate quadrangle questions.

## The periodic tiling

Set $X=(1,0)$, $Y=(0,1)$, $Z=(-3,4)$, $U=X+Y$ and $V=Y+Z$. Use the hexagon with consecutive vertices
$$P_0=0,\quad P_1=X,\quad P_2=U,\quad P_3=X+V,\quad P_4=V,\quad P_5=Z.$$
It is the intersection of the strips $0\le y\le5$, $-3\le x\le1$ and $0\le4x+3y\le7$. Its area and the covolume of $\mathbb ZU+\mathbb ZV$ are both $8$. If the hexagon and its translate by $mU+nV$ have overlapping interiors, then
$$|m-3n|<4,\qquad |m+5n|<5,\qquad |7m+3n|<7.$$
The first two inequalities allow only $n=0,\pm1$. For $n=1$ they require both $m\ge0$ and $m<0$; $n=-1$ is symmetric. For $n=0$ the third gives $m=0$. The periodic union is closed and covers a fundamental domain up to measure zero, so it covers the plane. Opposite edges are paired by translations $V,U-V,U$, up to sign. Thus it is face-to-face.

Write $M=X/2$. Cut each hexagon from $M$ to $M+V$. The two incident hexagons use the same midpoint on each horizontal seam. The resulting tiling has one pentagon $R=(M,P_1,P_2,P_3,M+V)$ and its central image $L$ per lattice cell. Both are strictly convex, with area $4$ and edge lengths $(1/2,1,5,1/2,\sqrt{34})$ in the order of $R$. The vertex types are $B=0,W=X,M$, and their lattice translates.

Uniformly small vertex displacements retain a strictly convex face-to-face tiling. Triangulate each base tile from its vertex average, send the average to the new average and interpolate affinely. There are finitely many original triangle shapes, so for small displacements the map is $\operatorname{id}+g$ with $g$ Lipschitz of constant less than one on triangles, hence also globally by subdividing straight segments. For every $y$, the equation $x=y-g(x)$ has a unique solution by contraction. This gives a homeomorphism. Strict convexity persists for small displacements. The argument applies to all periods and infinite fields in the same uniform neighborhood.

## Rank on finite tori

Let $F_n$ be the area and perimeter deviations on the torus of period $n$ in both lattice coordinates, omitting one area equation. This is real analytic near the base, and the omitted equation is automatic by the fixed total area. Consider a Fourier mode $(z,w)$ with $z^n=w^n=1$. Denote its origin displacement vectors by $B,W,H$ at the black, white and midpoint vertices. The ordered $R$ displacements are $H,W,zB,wW,wH$; their images under the base central inversion have displacements $wH,wB,(w/z)W,B,H$, in that order.

For incoming and outgoing directed edges $e_-,e_+$, the area and perimeter gradients at the intervening vertex are $-J(e_-+e_+)/2$ and $\widehat e_--\widehat e_+$, with $J$ the counterclockwise quarter-turn and hats denoting unit vectors. Use columns for area and perimeter. The matrices at $P_2,P_1,P_3$ are, respectively,
$$M_0=\begin{pmatrix}5/2&3/5\\3/2&1/5\end{pmatrix},\qquad N_0=\begin{pmatrix}1/2&1\\-1/4&-1\end{pmatrix},\qquad N_1=\begin{pmatrix}2&2/5\\7/4&4/5\end{pmatrix}.$$
Set $N=N_0+wN_1$ and $K=K_0+wK_1$ with $K_0,K_1$ the corresponding matrices at the midpoints. The first column of $K(1)$ is $JV=(-5,-3)$. The area-perimeter variations are
$$
\begin{aligned}
 R&:\ zM_0^{\mathsf T}B+N^{\mathsf T}W+K^{\mathsf T}H,\\
 L&:\ -w\bar N^{\mathsf T}B-(w/z)M_0^{\mathsf T}W-w\bar K^{\mathsf T}H,
\end{aligned}
$$
where the bar substitutes $w^{-1}$.

A row dependence with vectors $x,y$ must cancel the original-vertex columns, giving $zM_0x=w\bar N y$ and $Nx=(w/z)M_0y$. Thus $y=(z/w)Tx$ and $(I-\bar TT)x=0$ for
$$T=M_0^{-1}N=\begin{pmatrix}-5/8&-2\\55/16&10\end{pmatrix}+w\begin{pmatrix}13/8&1\\-55/16&-7/2\end{pmatrix}.$$
For $k=w+w^{-1}$ one has
$$\det(I-\bar TT)=\frac5{32}(k-2)(62-9k).$$
Indeed the determinant is quadratic in $k$, with leading coefficient $(5/8)(-9/4)$ and values $0,-50$ at $k=2,-2$, respectively, by substitution in $T$. Since $k\in[-2,2]$, the original-vertex block has rank four unless $w=1$. At $w=1$, the matrix $T(1)$ is upper triangular with first row $(1,-1)$ and second row $(0,13/2)$. Thus $x$ is a multiple of the first unit vector and $y=zx$. The midpoint equation $(1-z)K(1)x=0$ kills this dependence unless $z=1$. The one remaining dependence is total area. Fourier decomposition gives real rank $4n^2-1$, so $F_n$ is a submersion at the base.

## Separating every pair

In a sufficiently small neighborhood the singleton edge lengths $1,5,\sqrt{34}$ and the common value $1/2$ lie in four disjoint bands. A congruence, after identifying $L$-labels with $R$-labels using base symmetry, fixes all three singleton labels. No nonidentity dihedral permutation on a pentagon’s edges fixes three labels. Different parent cells can therefore be separated by their respective cut lengths. Inside one parent, compare the matched horizontal sides $MP_1$ and $(M+V)P_4$.

*Different parents.* Read the full first-variation matrix as $[D\ E]$ over the real Laurent polynomial ring in the shift variables $z,w$, with $D$ the square original-vertex block and $E$ the midpoint block. The determinant $d=\det D$ is not zero, by the rank calculation at $w\ne1$. Apply $H=dV$ and $(B,W)=-\operatorname{adj}(D)EV$ as shift operators to one delta on the lattice. This real field has finite support and solves all the linearized constraints. The derivative of the squared cut length, whose endpoints differ by $V$, is the nonzero Laurent operator $2\|V\|^2(w-1)d$ applied to the delta.

On all sufficiently large odd tori, the resulting nonzero derivative profile is supported in two coordinate intervals of width less than $n/2$. It has no nontrivial translation symmetry: a nonzero translation has a nonzero component of odd order $m\ge3$ in some coordinate; the orbit’s $m$ equally spaced residues cannot lie in such an interval. Consequently, for any two cells, some translate of this field produces different derivatives there.

*Mates in one parent.* Use $w=1$ and $z\ne1$, set $zB=v=(1,2)$, $W=-v$ and $H=0$. The area columns of $M_0,N(1)$ agree, and the perimeter columns are $p=(3/5,1/5)$ and $q=(7/5,-1/5)$ with $(p-q)\cdot v=0$. Both tile equations vanish. The two matched horizontal length derivatives at the origin are $-1$ and $-z^{-1}$. These differ; a real or imaginary part of the Fourier field, translated to the cell in question, gives the required real tangent direction.

Thus on every sufficiently large odd torus each pair has an analytic marker $G$, the relevant length or squared-length difference, whose nonzero value rules out congruence and whose derivative on $\ker DF_n$ at the base is nonzero.

## An exact plane tiling

Use the analytic finite-torus iteration of the [earlier hexagon construction](https://github.com/alexlegeartis/MathNotSlop/blob/86314bf2/results/geometry/fair-hexagonal-tiling/proof.md). Choose increasing divisible odd periods $n_j$ above the separating threshold and increasing finite cell windows $W_j$ exhausting $\mathbb Z^2$, each injective modulo $n_j$. Call a solution at stage $j$ good if its replication to its own and every future period has full constraint rank and all tangent marker derivatives nonzero. These properties hold at the base. They are analytic nonvanishing tests: for $A=DF_n$, test $\det(AA^{\mathsf T})$ and
$$\big\|[\det(AA^{\mathsf T})I-A^{\mathsf T}\operatorname{adj}(AA^{\mathsf T})A]\nabla G\big\|^2.$$
When $A$ has full row rank, the bracketed operator is a nonzero scalar times orthogonal projection onto $\ker A$.

Replicate the current good solution to the next torus. By full rank the exact level has a connected local real analytic chart through the replicated point. All the countably many goodness tests for its own and future periods are nonzero at the center, so their nonzero loci on this chart are open dense. Every marker for a pair in the next window has nonzero differential along the chart at the center, so its value is also nonzero on an open dense set. By Baire there is a good solution arbitrarily close to the replicated one with all those values nonzero.

After each stage choose a radius $\delta_j$ less than the stability radius of all its finite separations. Start with a radius inside the common geometric neighborhood; arrange $\delta_{j+1}<\delta_j/2$ and move by less than $\delta_j/2$ at the next step, viewing each periodic array as a plane vertex field. The uniform limit lies within $\delta_j$ of each stage, maintaining all recorded distinctions and the face-to-face tiling. The two equalities on each tile hold in the limit by continuity. Any two plane tiles eventually occur together in a finite window, completing the proof.

## Related Work

[Frettlöh’s 2016 survey, §3](https://arxiv.org/pdf/1603.09132v1#page=4), later published in [Discrete Geometry and Symmetry (2018)](https://doi.org/10.1007/978-3-319-78434-2_9), leaves the fair vertex-to-vertex pentagon entry open. [Frettlöh and Richter, Theorem 1.1](https://doi.org/10.55016/ojs/cdm.v20i1.74719), construct fair incongruent pentagons, but explicitly specify that their tiling is not vertex-to-vertex. Their nearby quadrangle construction also lacks that condition. Their 2025 paper is the nearest exact-source antecedent found in the literature checked through December 2026. The earlier SLOP hexagon construction supplies the analytic torus iteration, not the split-pentagon tiling, rank calculation, or the same-parent separation.

## AI Usage

OpenAI Dot developed the split-hexagon construction, its Fourier rank calculation, and the two separation arguments, and adapted the earlier SLOP torus iteration. The proof uses exact algebra and does not rely on exhaustive computation or Lean formalization.

## AI Reviewers

An independent OpenAI reviewer checked the base tiling, the exact Fourier equations and rank, both marker constructions, and the nonlinear Baire iteration and uniform-limit argument.
