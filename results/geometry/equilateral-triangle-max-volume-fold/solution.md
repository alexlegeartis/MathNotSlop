# The Maximum Volume Folded from an Equilateral Triangle (2007)

The maximizing Alexandrov gluing of a unit-area equilateral triangle is unique up to symmetry and has volume \(0.05574488<V<0.05574490\). The folding parameter is specified by a sextic polynomial and a rational isolating interval. The square has a larger maximum.

# Exhaust all gluing parameters

Measure the perimeter of the side-one triangle in arclength units, with corners at \(0,1,2\pmod3\). A path tree is a perimeter-halving gluing \(s\sim 2t-s\bmod3\). The two fixed endpoints are \(t,t+3/2\). The triangle's rotations and reflections and the interchange of the endpoints reduce to \(0\le t\le1/4\). The only cone vertices at interior parameters are the three original corners, each glued to a smooth boundary point, and the two fixed endpoints. The gluing at \(t=0\) is the ordinary flat double along a reflection axis.

Every degree-three junction requires at least two 60-degree corners (two smooth preimages and even one corner already exceed \(2\pi\)). There cannot be two such junctions. A degree-four junction requires all three corners and one smooth point, has total angle \(2\pi\), and leaves only the four fold-point leaves as cone vertices. A degree-five junction is impossible. The Y with three corners at its junction has precisely the junction and three leaves as cone vertices. Every other Y has exactly two corners at the junction. Normalize the corners to \(0,1\). If the smooth occurrence of the junction lies in the included side \((0,1)\), then the branch corresponding to the other arc \([1,3]\) folds about its midpoint, the remaining corner \(2\). That corner is a leaf, not an additional vertex: this case has only the junction and three leaves as cone vertices. If the smooth occurrence instead lies on the complementary arc, the reflection exchanging the first two corners allows us to write it as \(1+t\), \(0<t\le1\). On the arcs between consecutive junction occurrences \(0,1,1+t,3\), the gluing is the arclength reflection about the midpoint of each arc, since each arc runs out and back along one branch. Interior \(0<t<1\) gives five cone vertices: the junction, the three leaves, and the remaining corner. The endpoint \(t=1\) has three corners at the junction and is already covered.

Flat doubles have zero volume. For four vertices the elementary tetrahedral isoperimetric inequality \(V^2\le S^3/(216\sqrt3)\) bounds their unit-area volume by \(0.052\). One proof: for four outward area vectors \(n_i\), their sum is zero, and the absolute determinant \(d\) of any three is \(9V^2/2\). The matrix \(\sum_i n_i n_i^\top/|n_i|\) has trace \(S\) and determinant \(d^2 S/\prod_i |n_i|\) by Cauchy–Binet. Bound the determinant by \((S/3)^3\) and the product by \((S/4)^4\). Thus only the path and the one Y family remain.

# Seven explicit triangulations

The verifier uses coordinates \((x,y)\) with squared length \(x^2+3y^2/4\), so the equilateral-triangle corners are \((0,0),(1,0),(1/2,1)\). The two boundary lists contain vertices at these arclengths:
\[
\begin{array}{c|l}
\text{path}&(t,\ 2t,\ 1,\ 1+2t,\ 3/2+t,\ 2,\ 2+2t,\ 3)\\
\text{Y}&(0,\ 1/2,\ 1,\ 1+t/2,\ 1+t,\ 2,\ 2+t/2,\ 2+t)
\end{array}
\]
The lists are indexed from 0. A directed seam tuple \((a,b,c,d)\) maps \(a\) to \(c\) and \(b\) to \(d\), length-preservingly with opposite boundary orientation. The path seam tuples are \((0,1,0,7)\), \((1,2,7,6)\), \((2,3,6,5)\), \((3,4,5,4)\), and Y seam tuples are \((0,1,2,1)\), \((2,3,4,3)\), \((4,5,0,7)\), \((5,6,7,6)\). These follow from the arclength identities in §1. 

Every net in the checker is given as nine paths between boundary vertices. An entry \((i,j)\) is the straight chord in the triangle; an entry with a third field lists which directed seams are crossed. For reference: the path candidates share chords \(16,14,64,70,65,34\) and the path \(30\) crossing \((1,2,7,6)\); the remaining pairs are

- \(13,04\), both crossing \((7,6,1,2)\);
- straight \(60\), and \(04\) crossing \((7,6,1,2)\);
- both straight \(60,13\).

The Y candidates share straight chords \(13,17,43,56\). Put \(S=(0,7,4,5)\) and \(T=(2,1,0,1)\). The additional five paths in the four Y nets are
\[
\begin{array}{c|l}
 (0,1/2)&41,\ 47,\ 16[S],\ 37[T,S],\ 36[T,S]\\
 (0,1/2)&41,\ 47,\ 46,\ 16[S],\ 36[T,S]\\
 (1/2,1)&46,\ 16,\ 36,\ 21,\ 07\\
 (1/2,1)&46,\ 16,\ 36,\ 07,\ 37[T].
\end{array}
\]
A bracket indicates the seam word after the two endpoint indices. This specifies actual straight developed lines, not guessed crease lengths.

For a word of directed seams compose the orientation-preserving isometries that bring each successive copy of the original triangle into the plane of the preceding copy, matching the specified endpoints. Use the straight line segment from initial point to the last developed endpoint. Its intersection with each seam is solved by a two-by-two determinant. The checker verifies that seam intersections come strictly between the path endpoints, strictly inside a seam segment, and in the correct order, and that each split piece has midpoint strictly inside its triangle copy. The latter check excludes spurious boundary walks. All parts are local geodesics after gluing. Their total length is that of the developed segment, so squared edge lengths are rational functions of \(t\).

The same code verifies that pieces meet only at designated endpoints, with no proper crossings, collinear overlaps, or unwanted endpoint-on-interior intersections. A chord along a side must be a whole paired boundary subinterval; its interior and the interior of its mate cannot meet an extra split point, and no two such chords represent the same interval. For transversely crossed seams, the code compares the exact positions along the same identified interval, using reversed arclength where appropriate. Thus the nine edges form an embedded \(K_5\) with one edge omitted on the sphere, hence six triangular regions. There are no cone points inside them. A flat disk with three local geodesic sides has corner-angle sum \(\pi\) by Gauss–Bonnet, and its planar development has degree one onto the Euclidean triangle; thus those regions are genuine Euclidean triangles with the computed lengths. This argument does not assume the chosen net exhausts all possible crease patterns: finding one convex realization per parameter proves its correctness by Alexandrov uniqueness.

# Reconstruct and compare exactly

Use the triangle of the three non-apex vertices as the base. Let \(G\) be its \(2\times2\) Gram matrix from its three squared edge lengths, \(d=\det G\), and \(r_v\) the two scalar products of an apex \(v\) with the two base edges, as computed by the law of cosines. The two nontrivial projection barycentric coordinates are \(G^{-1}r_v\), the third being one minus their sum. Write these barycentrics as \(p_{v,j}\) and put \(H_v=L_{av}-r_v^\top G^{-1}r_v\), where \(L_{av}\) is the squared distance to the base point \(a\) at the origin. If \(d,H_i,H_j>0\), put the missing edge's two vertices on opposite sides of the base. Their segment crosses its interior exactly when all three signs of \(p_{i,m}\sqrt{H_j}+p_{j,m}\sqrt{H_i}\) are positive. The code compares squares for mixed coefficient signs. That condition makes the hull exactly the union of the two tetrahedra with the common triangular base and the six required facets.

With \(E=dH_i,F=dH_j\), the squared volume is \((E+F+2\sqrt{EF})/36\). To show \(V<159/10000\) at side length one the program verifies both \(B=36(159/10000)^2-E-F>0\) and \(B^2-4EF>0\). It projects every numerator and denominator of every sign expression used for net geometry and convexity to the parameter line, isolates each real root, and cross-checks every isolation count using Sturm's rule. The exact sign test at a rational point of each open interval then proves coverage and the inequality, because the signs are constant between consecutive roots.

The replay reports 26 path cells, 26 same-branch Y cells (\(0<t<1/2\)), and 11 remaining Y cells (\(1/2<t<1\)). The path switches at \(1/10,1/7\); the first Y pair switches at the root of \(t^2-13t/14+1/7\) in \((0,1/2)\); the final Y pair switches at \(2/3\). These section points and the other excluded cuts are handled by continuity. In each parameter family the arclength quotient metrics vary continuously via affine fan maps from the center to their boundary breakpoints; the maps and their inverses tend to the identity in their Lipschitz constants. Convex Hausdorff compactness, continuity of boundary intrinsic metrics (including doubled planar limits) and Alexandrov uniqueness then give volume continuity, as in the square proof. At \(1/4\) for the path and \(1/2\) for Y the displayed boundary lists remain nondegenerate, so the same continuity applies there. At other endpoints we use the explicit flat or tetrahedral cases already listed. The strict bound from open cells is at worst weak after continuity. Finally \(S=\sqrt3/4\) for unit side length, and
\[
 (159/10000)^2\,\frac{64}{3\sqrt3}<(5581/100000)^2
\]
strictly, giving the preliminary upper bound. We now determine the maximum exactly.


# The maximum for the Y family

Replace the side-one volume cap in the preceding certificate for all nets except the last Y net by \(3/200\); the exact tests still pass on every relevant cell. That cap normalizes to a volume \(<0.053\) at unit area. The flat and at-most-four-vertex gluings are also \(<0.053\). The last net is the convex realization over \(2/3<t<1\), apart from finitely many cuts covered by continuity; its base tetra Gram determinants from the chord and seam data simplify to
\[
 E=4(1-t)^2 C(t),\quad F=G(t)C(t),\qquad
 C(t)=\frac{t^2(2-t)(2t-1)}{128},\quad G(t)=4t^2-9t+6.
\]
In this interval the raw volume is
\[
 V(t)=\frac{\sqrt{C(t)}}6\big(2(1-t)+\sqrt{G(t)}\big).
\]
The derivative has the sign of \(\alpha\sqrt G+\beta\), where
\[
 \alpha=2(1-t)C'-4C,\qquad \beta=(CG)' .
\]
On \([2/3,1]\) both radical arguments are positive. The polynomial \(\alpha^2 G-\beta^2\) is the sextic displayed above times a factor having no roots anywhere on \([2/3,1]\). The sextic has exactly one root in this interval. Both facts are certified by exact Sturm counts; the sign of \(\alpha\sqrt G+\beta\) is positive at \(2/3\) and negative at 1 by rational squared comparisons. Continuity therefore gives exactly one derivative change, and the unique maximum lies at that root. The checker uses the rational isolator
\[
 \frac{1587105988}{1852349749}<t_*<\frac{80237673}{93647327}.
\]
Rational interval evaluation of the displayed volume expression on this interval, with outward square-root enclosures, gives the stated normalized bounds (compare fourth powers to remove the source-area square root). The lower bound at the stationary point is greater than \(0.053\), so it exceeds all the other cases.


# References

- [Akiyama and Nakamura, *Foldings of Regular Polygons to Convex Polyhedra I: Equilateral Triangles*](https://doi.org/10.1007/978-3-540-30540-8_4), 2005. This gives the classification of equilateral-triangle folds.
- E. D. Demaine, M. L. Demaine, A. Lubiw, and J. O'Rourke, [*Examples, Counterexamples, and Enumeration Results for Foldings and Unfoldings between Polygons and Polytopes*](https://arxiv.org/abs/cs/0007019), Smith College Technical Report 069, 2000. See the gluing trees and Table 5 on equilateral triangles.
- [Kano, Ruiz, and Urrutia, §3.3](https://www.matem.unam.mx/~urrutia/online_papers/Akiyama-Article.pdf#page=20), [DOI](https://doi.org/10.1007/s00373-007-0720-5), 2007. This records the conjecture for unit-area regular polygons.
- [*The Maximum Volume Folded from a Square*](https://github.com/alexlegeartis/MathNotSlop/blob/090878afa5b1e89f9d72aace050337054703431c/results/geometry/unit-square-max-volume-fold/note.pdf). This gives the square comparison and the continuity argument for folded intrinsic metrics.
