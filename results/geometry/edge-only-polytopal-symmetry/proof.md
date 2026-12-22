# The question

> “Do we need to color both vertices and edges if we restrict to dimension $d\ge3$?” *Winter’s 2021 dissertation, [Question 12, p. 142](https://martinwintermath.github.io/pdf/phd/thesis.pdf#page=142) (Winter 2021); restated for edge-only coloring in [Question 6.3 of the August 2021 preprint](https://arxiv.org/pdf/2108.13483v1#page=13) (Winter 2024).*

Winter (Winter 2024) showed that using both the vertex and edge orbits captures the linear or orthogonal symmetry group under consideration. For three-polytopes with cyclic faces, Morozov (Morozov 2020) had shown that edge-length-preserving combinatorial symmetries are realized by isometries. Here we retain the edge orbits, not merely the edge lengths, and remove all vertex colors in every dimension at least three. In particular this does not address Winter’s separate question about metric coloring alone.

# The edge-orbit theorem

Write $x_i$ for the vertices of $P$, $X$ for the matrix with rows $x_i^{\mathsf T}$, and $G$ for either its full linear or its full orthogonal symmetry group. A color is the $G$-orbit of an unordered edge. We prove that every automorphism of the edge graph preserving these colors is induced by a member of $G$. The converse follows from the definition of the colors.

We use the Izmestiev matrix $M$, the negative Hessian of the volume of the polar with respect to its facet supports at the all-ones support vector. Its off-diagonal entries are negative on edges and zero off edges. It has exactly one negative eigenvalue, and $$\ker M=\operatorname{col}X,\qquad \dim\ker M=d .$$ These are the properties of Izmestiev’s theorem (Izmestiev 2010, Theorem 2.4). Every linear symmetry of $P$ preserves $M$ by simultaneous permutation of its rows and columns (Winter 2024, Proposition 4.6 in the preprint). Indeed, the symmetry acts on the polar by inverse transpose, with the supports permuted, and preserves volume because its determinant has absolute value one.

#### The only possible lost vertex information.

Let $\sigma$ preserve the edge colors, and let $S$ be its permutation matrix. If it preserves each $G$-orbit of vertices, it preserves the diagonal of $M$. It already preserves the off-diagonal entries by the edge colors. Consequently it preserves $\operatorname{col}X$, so its permutation of the vertices is induced by an invertible linear map.

Otherwise, suppose $i$ belongs to one vertex orbit and $\sigma(i)$ to another. An edge and its image have the same unordered pair of endpoint orbit labels. Thus every neighbor of $i$ lies in the orbit of $\sigma(i)$, and its image lies in the orbit of $i$. Propagating over the connected graph shows that there are precisely two vertex orbits $A,B$, that every edge joins the two, and that $\sigma$ swaps them.

#### The two diagonal values.

In this case $G$-invariance makes the matrix $$M=\begin{pmatrix}u I_A&-N\\-N^{\mathsf T}&v I_B\end{pmatrix}.$$ The two row equations in $MX=0$ give $uX_A^{\mathsf T}X_A=vX_B^{\mathsf T}X_B$. Neither Gram matrix is zero, because the interior origin is not a vertex. Thus $u,v$ have the same nonzero sign or both vanish. They cannot both be negative: each shore has at least $d$ vertices by the minimum degree bound for a $d$-polytope, so a coordinate subspace of dimension at least $d$ would be negative definite. If both vanish, the nonzero eigenvalues of $M$ are the positive and negative singular values of $N$. Exactly one negative eigenvalue gives $\operatorname{rank}M=2$, and hence $|A|+|B|=d+2$, contrary to $|A|+|B|\ge2d>d+2$. Therefore $u,v>0$.

Let the positive diagonal matrix $D$ have entries $\sqrt{v/u}$ on $A$ and $\sqrt{u/v}$ on $B$. Since $\sigma$ swaps the diagonal values and preserves all off-diagonal entries, $$S M S^{-1}=DMD,\qquad
 S\operatorname{col}X=D^{-1}\operatorname{col}X .$$ The matrices $SX$ and $D^{-1}X$ have rank $d$ and differ by an invertible right multiplier. Thus the hull $P'$ of the scaled rows of $D^{-1}X$ is linearly equivalent to $P$, with labels permuted by a graph automorphism. In particular all rows are still vertices, and the two shores still have no internal edges in $P'$.

If $u\ne v$, the radial factors are different. Let the larger be $r$ on one shore and the smaller $s$ on the other. Expose a two-dimensional face of $P$ by a linear functional $\ell$ with maximum $b>0$, which is positive because the origin is interior. The face cycle alternates shores, so it has at least two vertices on the larger-scale shore. In $P'$ the maximum of $\ell$ is $rb$, attained exactly at the scaled copies of these vertices: values from the other shore are at most $sb<rb$. The exposed face of $P'$ therefore has positive dimension with vertices on just one shore. It has an edge, contradicting bipartiteness. Hence $u=v$, and $\sigma$ again preserves $M$ and is induced by a linear symmetry.

#### The orthogonal group.

For the orthogonal choice of $G$, let $T$ be the linear map just obtained. Since $\sigma$ preserves the orthogonal edge orbits, $H=T^{\mathsf T}T-I$ satisfies $x_j^{\mathsf T}H x_i=0$ for adjacent vertices $i,j$. If it also preserves the vertex orbits, then $x_i^{\mathsf T}H x_i=0$. The vertex and its neighbors span the ambient space, because the incident edge directions generate the full-dimensional tangent cone. Thus $Hx_i=0$. If the two orbits are swapped, the positive diagonal in $MX=0$ instead puts $x_i$ in the span of its neighbors, so the neighbors alone span and again $Hx_i=0$. As the vertices span $\mathbb R^d$, this gives $H=0$, so $T$ is orthogonal.

Recentring an arbitrary full-dimensional convex polytope at its vertex centroid gives the same result for Euclidean isometries, since every such isometry fixes that centroid.

# AI Usage

An OpenAI research agent derived the proof, using endpoint orbits, the Izmestiev kernel and a supporting two-face to eliminate unequal scalings of the two vertex classes. The proof is analytical; it uses no computational certificate or formal proof checker.

# AI Reviewers

An independent OpenAI reviewer checked the source question, the matrix signs and kernel, the forced two-orbit case, the exposed-face contradiction, and the recovery of orthogonality.





Izmestiev, Ivan. 2010. “The Colin de Verdière Number and Graphs of Polytopes.” *Israel Journal of Mathematics* 178: 427–44. <https://doi.org/10.1007/s11856-010-0070-5>.





Morozov, E. A. 2020. “Symmetries of 3-Polytopes with Fixed Edge Lengths.” *Siberian Electronic Mathematical Reports* 17: 1580–87. <https://doi.org/10.33048/semi.2020.17.110>.





Winter, Martin. 2021. “Spectral Realizations of Symmetric Graphs, Spectral Polytopes and Edge-Transitivity.” PhD thesis, Technische Universität Chemnitz. <https://martinwintermath.github.io/pdf/phd/thesis.pdf>.





———. 2024. “Capturing Polytopal Symmetries by Coloring the Edge-Graph.” *Discrete & Computational Geometry* 71: 1003–20. <https://doi.org/10.1007/s00454-023-00560-7>.




