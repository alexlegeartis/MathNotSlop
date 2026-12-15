# A Volume Bound for Folds of the Regular Pentagon (2007)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** Every Alexandrov perimeter gluing of a regular pentagon of area one has volume \(<0.054\). This is strictly below the best square fold, whose volume exceeds \(0.05584679309\).


## Classification of all gluing parameters

Take boundary arclength in side-length units, with the corners at \(0,\ldots,4\pmod5\). A regular pentagon has corner angles \(108^\circ\). A degree-three gluing-tree junction requires exactly three corners: two corners and a smooth boundary point already have angle sum \(396^\circ\), whereas three corners have sum \(324^\circ\). Higher valence is impossible, and there is at most one degree-three junction because two would require six corners. Thus every gluing tree is a path or a Y. This is the setup of Akiyama–Nakamura, *Foldings of regular polygons to convex polyhedra. II: Regular pentagons*, J. Indones. Math. Soc. 9(2) (2003), pp.89–99, MR2023091 ([author bibliography](https://www.jin-akiyama.com/paper_eng.html)). The entire original article was not recovered; the classification here follows directly from the general gluing-tree lemma.

The path is the perimeter-halving gluing \(s\sim2t-s\bmod5\). Interchanging the two fixed points at \(t,t+5/2\), rotations by one side and reflection give \(0\le t\le1/4\). The endpoint \(t=0\) is a flat double.

The Y consists of three perimeter arcs between the three chosen corners, each glued to itself by arclength reflection about its midpoint. Up to the pentagon's dihedral group the cyclic positive integer gaps are \((1,1,3)\) and \((1,2,2)\). In the latter case the two remaining corners are both leaves; the junction and the three leaves are the only cone vertices, so the square theorem's tetrahedral area bound gives \(V\le(216\sqrt3)^{-1/2}<0.052\) at unit area. In the former case the two remaining corners are paired on the length-3 branch, yielding exactly five cone vertices.

## The five-vertex Y, exact geometry and volume

Use a regular pentagon of circumradius one. Normalize its junction corners to \(s=0,1,2\). Index the boundary at arclengths \(0,1/2,1,3/2,2,3,7/2,4\). Their folded labels are \((0,1,0,2,0,3,4,3)\), with 0 the junction, 1 and 2 the leaves on length-1 arcs, 3 the paired corners and 4 the last leaf. The nine straight chords
\[
 13,\ 17,\ 16,\ 35,\ 36,\ 21,\ 23,\ 07,\ 56
\]
form an embedded \(K_5\) minus \(04\) on the quotient. In the cyclic list nonboundary chords have no alternating ends, and direct boundary segments use distinct identified intervals. Thus all six triangular discs are Euclidean facets in any compatible convex bipyramid realization.

Write \(q=\sqrt5\). The squared lengths on base \(1,2,3\) have
\[
 A=L_{12}=(5+q)/8,\qquad L_{13}=L_{23}=(15+q)/8.
\]
The other six lengths are
\[
 L_{01}=L_{02}=L_{34}=(5-q)/8,\quad
 L_{03}=(5-q)/2,\quad L_{14}=L_{24}=(5+2q)/4.
\]
The three base vertices can be put at \((-\sqrt A/2,0,0),(\sqrt A/2,0,0),(0,\sqrt{L_{13}-A/4},0)\). The projections of the two apices onto its symmetry median have, in units of the median, \(y\)-coordinates \((-19+20q)/149\) and \((88+25q)/149\). Both are strictly between 0 and 1, and the squared heights \((45-16q)/149\) and \((95+49q)/596\) are positive. Put them on opposite sides. This reconstructs the convex bipyramid and verifies the exact fold by Alexandrov uniqueness. If \(E,F\) are the two tetrahedron Gram determinants, the code regenerates the edge lengths from the planar circumradius-one coordinates and checks
\[
 E=(25-5q)/128,\qquad F=(75+35q)/256.
\]
Then \(V^2=(E+F+2\sqrt{EF})/36\). With source area squared \(S^2=(125+25q)/32\), the exact rational interval comparison in the checker gives \(V/S^{3/2}<0.051\). Its approximate numerical value is \(0.0501117572\).

## The two path triangulations and their volume bounds

For \(0<t<1/4\) index these 12 boundary positions:
\[
 (t,2t,1,1+2t,2,2+2t,5/2+t,3,3+2t,4,4+2t,5).
\]
Labels are \((5,0,1,4,2,3,6,3,2,4,1,0)\), naming original corners by 0–4 and the fixed points by 5–6. Common direct chords, specified by boundary indices, are
\[
 (1,5),(1,3),(11,0),(1,6),(10,8),(10,9),(10,0),(8,7),
 (8,9),(8,0),(8,6),(5,3),(7,6),(0,6).
\]
In the small candidate the additional edge between folded \(4,5\) crosses the paired seam \((1,2)\sim(11,10)\). In side-one coordinates with the bottom side from \((0,0)\) to \((1,0)\), write \(a=\cos72^\circ,\ b=\sin72^\circ\). The end on the adjacent side is \((1+2at,2bt)\); the opposite end develops to \((2t-at,-bt)\) across the seam. The developed edge crosses the seam at abscissa \((1+4t)/3\), strictly between \(2t\) and 1. Its squared length in side units is \((1+(3a-2)t)^2+9(1-a^2)t^2\). This replaces direct chord \((11,10)\) in the large candidate; that chord connects folded \(0,1\). The listed nets have noncrossing seams and chords, and no unspecified path edges are assumed. The common and extra edge lengths are encoded via scalar products of fifth roots of unity, all in \(\mathbb Q(\sqrt5)\).

In the large net the faces would be those of the pentagonal bipyramid with apices \(0,2\) and ring \((1,4,3,6,5)\). The small net is the octahedron on apices \(0,2\) and ring \((4,3,6,5)\) with a tetrahedral ear \(1,2,4,5\). In a strict convex realization of the small net, the ear can be cut along its neighbor triangle \(2,4,5\): all other vertices lie in the tangent cone at 1 and beyond the plane of the three neighbors, because a vertex on the near side would lie inside that ear tetrahedron. In either core the fan from apex 0 to all facets not incident to it gives tetrahedra \(0,2,i,j\) indexed by consecutive ring vertices. This decomposition is elementary and does not require the ring to be planar.

To bound the volume, we maximize each tetrahedron determinant over the internal axis length. Let \(x=|0-2|^2\). For each ring tetra, its three-by-three Gram determinant is
\[
 D_{ij}(t,x)=
  \det\begin{pmatrix}
 x &(x+a_i-b_i)/2&(x+a_j-b_j)/2\\
 (x+a_i-b_i)/2&a_i&(a_i+a_j-L_{ij})/2\\
 (x+a_j-b_j)/2&(a_i+a_j-L_{ij})/2&a_j
 \end{pmatrix}
\]
where \(a_i=L_{0i},b_i=L_{2i}\). This is a concave quadratic in \(x\), with coefficient \(-L_{ij}/4<0\). Its maximum over the entire real line is exact by completing the square, independently for each tetra. Thus the candidate volume is bounded by the sum of the square roots of these individual maxima, plus the ear contribution in the small case, all divided by 6. The code in [verify_pentagon_bounds.py](verify_pentagon_bounds.py) evaluates the resulting one-variable expressions using 2048 closed rational subintervals, outward \(\sqrt5\) and square-root enclosures, and exact losses. It proves a circumradius-one bound \(<0.196\) for both, which implies the stated unit-area bound \(<0.054\). The widest computed interval upper ends were approximately \(0.186282\) and \(0.193090\) before renormalization. This is strict even if an isolated hull is a limit of either net.

## The metrics

Sections 1–3 classify all gluings, compute the two branched cases, and supply the edge squares \(L_{ij}(t)\) of the two path candidates. Its [exact volume checker](verify_pentagon_bounds.py) gives \(<0.054\) as soon as one of the two candidates is certified convex for each path parameter. The task here is to prove that exhaustive realization.

For clarity, the large net subdivides the planar sheet into ten triangles. With the ordered boundary indices \(0,\ldots,11\) from Section 3, they are
\[
 (1,2,3),(1,5,6),(8,9,10),(10,11,0),(8,10,0),
 (6,7,8),(3,4,5),(5,1,3),(0,1,6),(6,8,0).
\]
The small net changes only the first and fourth triangles in this list. In their place are two triangles after unfolding across their shared glued boundary intervals. Explicitly, insert boundary points \(12\) between \(1,2\) and \(13\) between \(10,11\), at counterclockwise arclengths \((1+4t)/3\), \(5+2t-(1+4t)/3\). They are identified. The planar pieces \((12,2,3)\) and \((0,10,13)\) form the folded triangle \(145\), and \((3,1,12)\) and \((13,11,0)\) form \(045\). The other eight triangles coincide with those of the large net. The crease from boundary index 3 to 0 is straight in the development across \(12\sim13\), as follows from the planar formula in Section 3. The partition can also be reproduced by successively cutting the cyclic boundary along the listed chords. Plain boundary occurrences of one folded edge are identified by the arclength map. Thus there is no identification left between interiors of distinct proposed triangles.

## Reduction to a scalar ring equation

Let \(x=L_{02}>0\). Scale every spatial coordinate by \(2\sqrt{x}\), place \(p_0=0\) and \(p_2=(0,0,2x)\), and put \(a_j=L_{0j}, b_j=L_{2j}, z_j=x+a_j-b_j\). In these scaled coordinates the squared radial norms and adjacent dots are
\[
 A_j=4xa_j-z_j^2,\qquad
 C_j=\tfrac12\big(A_j+A_k+(z_j-z_k)^2-4xL_{jk}\big),
 \quad F_j=A_jA_k-C_j^2
\]
for successive \(j,k\) on the ring. The two cyclic lists are \((4,3,6,5)\) and \((1,4,3,6,5)\).

On the four-ring use \(x=x_0+tu\), \(x_0=(5+\sqrt5)/2\), and \(e_3=e_5=1,\ e_4=e_6=0\). On the five-ring use \(x=u\) and \(e_j=0\). Divide \(A_j\) by \(t^{2e_j}\), \(C_j\) by \(t^{e_j+e_k}\), and \(F_j\) by \(t^{2e_j+2e_k}\). These quotients are exact polynomials in \(t,u\) over \(\mathbb Q(\sqrt5)\), including at zero. Denote the normalized polynomials again by \(A_j,C_j,F_j\).

Define
\[
 R(t,u)+i\,H(t,u)=\prod_{(j,k)}\big(C_j+i\sqrt{F_j}\big).
\]
On the certified chart all \(A_j,F_j,x\) are strictly positive and \(R>0\). Each factor gives an angle in \((0,\pi)\), and on the five-ring the first and third angles are acute (the corresponding \(C_j\)'s are strictly positive). The sum of these angles lies strictly between \(0\) and \(4\pi\) in both cases. Therefore \(H=0\) is exactly the once-around positive ring closure, never a spurious winding.

A radial vector can be obtained from the preceding one by
\[
 v_k=\frac{C_j v_j+\sqrt{F_j}\,Jv_j}{A_j},
\]
where \(J\) rotates by \(90^\circ\). Start on the positive horizontal axis with norm \(\sqrt{A_j}\) at the first vertex, and use the shorter oriented run (forward or backward) to each other vertex. The actual scaled radial vector is \(t^{e_j}v_j\). At a root of \(H\) the two runs are consistent, and the constructed coordinates realize every prescribed ring length. The explicit construction uses only addition, multiplication, division and square roots.

For the small net, place \(p_1=p_4+t w\) on the other side of triangle \(245\) from vertex 0. To compute \(w\), let \(v=p_2-p_4,\ v'=p_5-p_4\) and \(n=v\times v'\). The three constraints are
\[
\begin{split}
 w\cdot v&=2x(L_{14}+L_{24}-L_{12})/t,\\
 w\cdot v'&=2x(L_{14}+L_{45}-L_{15})/t,\qquad
 |w|^2=4xL_{14}/t^2.
\end{split}
\]
All input length quotients are polynomials. Solve the two-by-two Gram system for the component of \(w\) in \(\operatorname{span}(v,v')\) and add the positive multiple of \(n\) that realizes the norm; the facet tests below certify this choice. This construction also consistently tracks the two other close pairs \(p_3=p_2+t w_3\) and \(p_5=p_0+t w_5\); their vertical quotients \((z_3-2x)/t,z_5/t\) are polynomials.

## Convexity and the interval certificate

For each oriented triangle \(ijk\) and each of the four unused vertices \(\ell\), test
\[
   \det\big[p_j-p_i,\ p_k-p_i,\ p_\ell-p_i\big]>0.
\]
Use the following orientations (each three-digit word is a face):
\[
\begin{array}{ll}
\text{small:}&043,234,036,263,065,256,054,145,152,124;\\
\text{large:}&014,241,043,234,036,263,065,256,051,215.
\end{array}
\]
On the small chart, factor out \(t\) whenever the four determinant rows include both members of a close pair \(05,23,41\). In the augmented point matrix, subtract the base row from the other row, then factor out \(t\); if the origin used for the three column differences was the other member, swap rows and record the minus sign first. For ordered positive \(t\), this normalization preserves the sign. With all signs strict these ten triangles are actual supporting facets. They form a triangulated sphere, and exhaust the facets (a convex hull with seven vertices has at most ten facets). Hence their Euclidean triangles realize exactly the intrinsic gluing. Alexandrov uniqueness removes any need to exclude other crease patterns by separate enumeration.

The standalone [Node.js verifier](verify_pentagon_coverage.js) implements the following certified step. Given a closed parameter interval \(T\) with midpoint \(m\), it proposes a larger closed interval \(U\) for \(u\). The proposal can be made in binary64, but is then tested as an exact dyadic interval. Every decision below uses fixed-scale, directed-rounded integer interval arithmetic with 100 binary places. Polynomial coefficients are generated exactly using pairs of rationals in \(\mathbb Q(\sqrt5)\) with common denominator \(2^{64}\), checked before conversion. The \(\sqrt5\) enclosure and all other square root enclosures use integer square roots.

1. Enclose the chart expressions on \(T\times U\), check \(A_j,F_j,x,R>0\) and both acute angles on the five-ring. By automatic differentiation certify \(H_u\ne0\) throughout. For each endpoint \(v\) of \(U\), enclose \(H(m,v)+H_t(T,U)(T-m)\). The two resulting intervals have opposite signs. Thus every \(t\in T\) has its unique root \(u(t)\in U\), and \(u'=-H_t/H_u\).
2. Check the required facet determinants directly on \(T\times U\). If needed, reduce the midpoint root enclosure by interval Newton, using the same nonzero enclosure of \(H_u\), and bound the determinant on the full interval using its midpoint value and the automatic-differentiation enclosure of its directional derivative along \((1,-H_t/H_u)\). Both enclosures are outward. This is a mean value bound for \(u(t)\), not interpolation of sampled folds.
3. For the exceptional boxes below, require the derivative, rather than the determinant value, to have the indicated strict sign. The determinant vanishes exactly at its algebraic anchor; ordinary monotonicity gives its strict sign on the claimed side.

The four exceptional boxes and their excluded ordinary determinants are:
\[
\begin{array}{c|c|l|c}
T&\text{net}&\text{determinants}&\text{derivative sign}\\
\relax[0,2^{-14}]&\text{small}&0436,0364,0361,2561,2564,1526&+\\
\relax[\xi-2^{-26},\xi+2^{-26}]&\text{small}&0541,1450&-\\
\relax[\xi-2^{-26},\xi+2^{-26}]&\text{large}&0145,0514&+\\
\relax[1/4-2^{-22},1/4]&\text{large}&0653,0365,2156,2561&-
\end{array}
\]
Here \(\xi=5202156770/2^{36}\).
On each box the verifier also checks inclusion of the exact anchor in the chart rectangle. This ensures the zeros refer to the branch selected by the unique root in the box, rather than another solution. The middle anchor is the \(t_c\) reconstructed in the appendix, using the supplied [exact isolator and geometry](verify_pentagon_flip.py); its \(x\)-coordinate is \(x_0-\frac12(5+7\sqrt5)t_c+(8\sqrt5-10)t_c^2\). The exact switch coordinates match the signs chosen in our chart, not a reflected ear: the support test \(0542>0\) makes \((p_2-p_4)\times(p_5-p_4)\cdot(p_0-p_4)<0\). The certified flat relation \(p_1=p_4+2(p_5-p_0)\) therefore puts \(p_1\) on the positive normal side used in Section 5. In the large-ring chart, the radial component of \(p_1\) is the positive combination \(v_4+2v_5\) of the (actual, unnormalized) radial vectors. It lies strictly in the positive angular gap from 5 to 4 (of width \(<\pi\)), so inserting 1 splits that gap into two positive increments, preserving exact closure and the same anchored hull. The verifier recursively covers the two ordinary closed intervals between the exceptional boxes, starting from their exact rational endpoints and bisecting each rejected interval with a strict depth cap. An accepted interval is never extrapolated. At overlaps, Alexandrov uniqueness identifies the resulting convex fold; the calculations need not globally follow or isolate nonconvex roots.

## Endpoint anchors

At \(t=0\) use \(u=4\sqrt5-20\). In the normalized four-ring, each pair of successive factors (first and second, third and fourth) has zero imaginary part and negative real part. To check the former, the first \(C\) is negative and the next positive in each pair, and \(C_j^2F_k=C_k^2F_j\). Thus both pair rotations are exactly \(\pi\). The points \(p_0,p_2,p_4,p_6\) are coplanar, and \(p_1=p_4,p_3=p_2,p_5=p_0\). The six listed exceptional determinants involve one point from each of the four clusters, so none has been divided by \(t\) and they vanish as claimed. The actual zero-parameter gluing is the doubled half pentagon by the original sheet's reflection symmetry.

At \(t=1/4\), set \(x=(5+\sqrt5)/4\). The ratios \(\sqrt{F_j/F_0}\) in the five-ring, indexed in ring-edge order starting from \(14\), are
\[
 1,\ (1+\sqrt5)/2,\ (3+\sqrt5)/4,\ (5+3\sqrt5)/8,\ (1+\sqrt5)/4 .
\]
Direct multiplication gives \(H=0,R>0\). Use horizontal coordinate scales \(\sqrt{A_0},\sqrt{F_0/A_0}\) for the \(x,y\) axes and keep the vertical scaling of §2. In ring order the scaled horizontal pairs are
\[
 (1,0),\ (1/3,1),\ (-(1+\sqrt5)/2,0),\
 (-(11+5\sqrt5)/12,-(1+\sqrt5)/4),\
 (1/3-\sqrt5/6,-(1+\sqrt5)/4).
\]
With \(z_j=x+a_j-b_j\), the three vectors \(p_3-p_0,\ p_6-p_5,\ p_1-p_2\) are parallel. This proves coplanarity in both listed hinge quadrilaterals. The [endpoint checker](verify_pentagon_endpoints.py) regenerates these identities algebraically. The \(t=1/4\) and \(t=t_c\) realizations also follow as the limits of the supported, nondegenerate triangulated boundaries on the incoming intervals.

The volume estimates in Section 3 for the two path nets and the branched folds now prove the theorem.

## Appendix: the exact crease change

### Find the exact axis length at a flat hinge

Write \(L_{ij}\) for the exact edge squares from the two nets. Their common planar four-sided region bounded by \(04,41,15,50\) is developed with diagonals \(45\) and \(01\). Its planar coordinates satisfy
\[
 p_0=p_5+(p_4-p_1)/2
\]
(as checked by the Gram system on the plane through \(1,4,5\)). Place vertex 2 of the ear tetrahedron at its fixed distances to \(1,4,5\). The axis length square \(x=|p_0-p_2|^2\) at a flat hinge is now determined, since \(p_0\) is in that base plane. The law of cosines gives
\[
 x_{\rm f}(t)=\frac{5+\sqrt5}{2}-\frac{5+7\sqrt5}{2}t+(8\sqrt5-10)t^2 .
\]
This is an exact algebraic expression, not a fit.

For ring \(j=(4,3,6,5)\) of the octahedral core, put the apices \(0,2\) on a vertical axis at heights 0 and \(\sqrt{x}\). Set \(z_j=(x+L_{0j}-L_{2j})/(2\sqrt{x})\), \(\rho_j^2=L_{0j}-z_j^2\); the adjacent radial vectors have scalar product \(c_j=(\rho_j^2+\rho_{j+1}^2+(z_j-z_{j+1})^2-L_{j,j+1})/2\) and positive oriented determinant \(s_j=\sqrt{\rho_j^2\rho_{j+1}^2-c_j^2}\). To remove denominators use \(A_j=4x\rho_j^2,C_j=4x c_j,D_j=A_jA_{j+1}-C_j^2\). The ring closes when the sum of its orientation increments \(\arg(C_j+i\sqrt{D_j})\) is \(2\pi\). In particular the cosine of the first two increments' sum equals the cosine of the other two increments' sum. Put
\[
 U=A_3C_0C_1-A_1C_2C_3,\quad
 E=A_3^2D_0D_1,\quad F=A_1^2D_2D_3.
\]
A polynomial necessary for cosine equality is \((U^2-E-F)^2-4EF=0\). Divide by the nonzero extraneous factor \(x^4A_1^2A_3^2\), obtaining \(P(t,x)\) in \(\mathbb Q(\sqrt5)[t,x]\). Substituting \(x_{\rm f}(t)\) in \(P\) and factoring has exactly one degree-14 factor; the other nonconstant factors are \(t^8\) and \((t-(3+\sqrt5)/4)^2\), up to a nonzero scalar. The checker regenerates the factor rather than relying on an expanded coefficient list.

### Certify the intrinsic fold at the switch

Multiplying the degree-14 factor by its \(\sqrt5\)-conjugate gives a rational polynomial. Exact Sturm isolation yields a single root in \((757/10000,7571/100000)\), with the narrower rational interval above; exact endpoint signs of the original factor confirm that it is its root too. On this interval at \(x=x_{\rm f}(t)\), exact interval arithmetic certifies positive radial squares and positive radical arguments. It discards the three sign possibilities other than \(U=\sqrt E-\sqrt F\) after the squaring step. The sine signs of the first two and last two positive increments' sums are opposite, so their cosine equality indeed gives total angle \(2\pi\), not a spurious branch.

Beginning from one radial vector, reconstruct the others by successive positively oriented rotations with the given dot and cross products. Supply \(p_1=p_4+2(p_5-p_0)\) to realize the ear exactly at the coplanar parameter. The Gram derivation of \(x_{\rm f}\) ensures that \(p_1\) has the required distance to 2, and the planar relation ensures its other two ear lengths. All eight remaining triangles are strict supporting facets, and \(0415\) is a convex quadrilateral with all other vertices strictly on its interior side. Each determinant sign is checked in exact rational intervals in the accompanying replay. The small and large planar nets in Section 3 both triangulate this same hull by opposite diagonals of the quadrilateral, so this realizes the actual metric by Alexandrov uniqueness.

### Which side realizes which triangulation

For the octahedral algebraic branch \(P(t,x(t))=0\), the checker gives \(P_x(t_c,x_{\rm f}(t_c))<0\) and \(\frac{d}{dt}P(t,x_{\rm f}(t))|_{t=t_c}>0\). The implicit function theorem therefore gives \(x'(t_c)-x_{\rm f}'(t_c)>0\). All geometric and radical inequalities selecting the correct projected cycle at the switch hold strictly, so this is an actual analytic cycle branch near \(t_c\). Relative to the plane through \(1,4,5\) orient the normal toward vertex 2, whose height \(h_2\) is positive. As point 0 rotates about edge \(45\) at the flat position, its projection into the plane has zero first derivative with respect to its signed height \(h\); thus the first derivative of \(x=|p_0-p_2|^2\) with respect to \(h\) is \(-2h_2<0\). Consequently on the immediate left, where \(x<x_{\rm f}\), vertex 0 is on the same side of the ear facet \(145\) as vertex 2. This is the convex side of that hinge. All other strict facets persist. The two adjacent triangles are indeed convex simultaneously: each side inequality is the appropriate oriented determinant of the same four quad vertices, with their order fixed.

For the pentagonal ring \(j=(1,4,3,6,5)\), the projected angle sum \(\Theta\) equals \(2\pi\) at the switch since the hull there already admits this triangulation. Its partial derivatives are evaluated by
\[
 \partial\Theta=\sum_j
 \frac{c_j\,\partial s_j-s_j\,\partial c_j}{c_j^2+s_j^2}.
\]
They give \(\Theta_x\ne0\) at the switch. On the analytic branch \(x'=-\Theta_t/\Theta_x\), the derivatives of the oriented side tests for both new facets \(014\) and \(015\), at the fourth quadrilateral vertex, strictly have the same signs as the strict corresponding tests at the outside vertex 2. They are therefore both convex on the immediate right. The other facets remain strict by continuity. This proves the stated local reconstruction without any extrapolation from sampled optimizations.

The exact replay is [verify_pentagon_flip.py](verify_pentagon_flip.py). All numerical approximations in its printout are informational. The global continuation is verified in Section 6.


## References

1. J. Akiyama and G. Nakamura, *Foldings of Regular Polygons to Convex Polyhedra II: Regular Pentagons*, 89–99; see [Akiyama's publication list](https://jin-akiyama.com/papers_eng.html).
2. E. D. Demaine, M. L. Demaine, A. Lubiw, and J. O'Rourke, [*Examples, Counterexamples, and Enumeration Results for Foldings and Unfoldings between Polygons and Polytopes*](https://erikdemaine.org/papers/AleksTR/), Smith College Technical Report 069, 2000, §9.
3. M. Kano, M.-J. P. Ruiz, and J. Urrutia, [*Jin Akiyama: A Friend and His Mathematics*](https://doi.org/10.1007/s00373-007-0720-5), Graphs and Combinatorics 23 (2007), 1–39, §3.3.
4. A. Kravatskiy, [*The Maximum Volume Folded from a Square*](https://mathnotslop.github.io/notes/unit-square-max-volume-fold/), 2026.


## AI disclosure

**AI usage:** OpenAI Dot with GPT-6.3 Astra (Max) assisted with the proof and code. **AI review:** OpenAI Dot independently reproduced the endpoint, switch, volume, and full-coverage certificates.
