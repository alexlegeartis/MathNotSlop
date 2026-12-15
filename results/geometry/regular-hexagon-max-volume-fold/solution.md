# The Maximum Volume Folded from a Regular Hexagon (2007)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

## Statement

Akiyama and Nakamura conjectured that the maximum volume attainable by folding a unit-area regular polygon is attained by folding the square. We settle the comparison with the regular hexagon by determining its optimal perimeter gluing.

**Theorem.** Among all Alexandrov perimeter gluings of a unit-area regular hexagon, the greatest volume is \(1/(18\,3^{1/4})=0.042213093647\ldots\). The unique maximizing gluing up to hexagon symmetry identifies three consecutive corners and folds each intervening perimeter arc about its midpoint. The resulting polyhedron is a tetrahedron. Its volume is strictly less than the square's maximum, which exceeds \(0.05584679309\).

## Gluing types

An Alexandrov perimeter gluing identifies boundary arcs by arclength, giving a topological sphere with total angle at each identified point at most \(2\pi\). The resulting metric is realized by a convex polyhedron, allowing doubled planar polygons. The image of the boundary is a gluing tree. The degree of each node is the number of boundary representatives there; their incident angles must sum to at most \(2\pi\) ([Demaine–Demaine–Lubiw–O’Rourke, gluing trees and §9](https://arxiv.org/pdf/cs/0007019#page=49)). Since the corner angle is \(2\pi/3\), every node of degree 3 consumes three distinct corners and is flat, and higher degree is impossible. There are at most two degree-three nodes. If there are two, they consume every corner and only the four leaves can be vertices. If there is one, the intervals between its three boundary occurrences have positive integer lengths summing to 6 and are each folded by midpoint reflection (the perimeter follows each branch out and back). For an arc of length \(l\), besides its leaf, it has \(\lfloor(l-1)/2\rfloor\) possible corner orbits. The three partitions \((1,1,4),(1,2,3),(2,2,2)\) thus contribute at most one nonleaf vertex in addition to the three leaves.

A path gluing is the arclength reflection \(s\mapsto2t-s\bmod6\), with fixed points \(X=s=t\) and \(Y=s=3+t\), on the unit-side hexagon whose corners are \(s=0,1,\ldots,5\). Rotations and reflections reduce it to \(0\le t\le1/2\); both endpoints are flat doubles along actual symmetry axes. Scaling to area one multiplies volume by \(S^{-3/2}\) where \(S=3\sqrt3/2\). Write \(V\) for the side-one volume until the final normalization.

## Classification of nonpath gluings

At degree 3 each boundary preimage is necessarily an original 120-degree corner, hence the junction is flat. The possible Y branch-length triples are, up to cyclic relabeling and reversing order, \((1,1,4),(1,2,3),(2,2,2)\) in unit-side arclength. Each interval is folded by the reflection about its midpoint: the boundary contour first traverses each branch to its leaf and then returns to its junction. Therefore the triples completely specify the gluing up to dihedral symmetry. In the final case all three leaves are corners, and the doubled triangle has volume zero.

For the first two cases the four cone points are the three leaves and one remaining pair of corners with two boundary representatives. Parameterize the original perimeter arclength \(s\bmod6\) with the original corners at integer values. The following lists are six actual embedded geodesic paths for the respective tetrahedral nets, in the edge order \(AB,AC,AD,BC,BD,CD\). An ordered pair gives the original boundary arclength endpoints of a straight segment.
\[
\begin{array}{c|llllll}
\text{branches}&AB&AC&AD&BC&BD&CD\\\hline
(1,1,4)&(1/2,3/2)&(1/2,5)&(1/2,4)&(3/2,3)&(3/2,4)&(3,4)\\
(1,2,3)&(1/2,2)&(1/2,5)&(1/2,9/2)&(2,4)&(2,9/2)&(4,9/2)
\end{array}
\]
For the first row the original arclengths at the junction are 0,1,2 and \(C\) has representatives \(3,5\). For the second row the junction is 0,1,3 and \(C\) has representatives \(4,5\). The cyclic order of the five boundary representatives for the four vertices is in both cases \((A,B,C,D,C')\). No endpoints alternate; the only boundary-side segment is \(CD\), whose seam mate \(C'D\) has no other selected edge in its interior. Thus the six selected geodesic segments embed \(K_4\) in the quotient sphere, and its four geodesic triangular disks are Euclidean triangles by developing each disk, whose interior has no cone point.

The two rows of squared lengths are
\[
(3/4,7/4,13/4,7/4,13/4,1), \qquad
(7/4,7/4,9/4,3,13/4,1/4).
\]
 The base-point \(A\) Gram matrices have positive first two principal minors and determinants \(9/8,45/64\); the tetrahedra exist and their volume squares are \(1/32,5/256\), respectively. Thus the first is larger. Its side-one volume is \(1/(4\sqrt2)\); replacing side-one area \(3\sqrt3/2\) by unit area gives \(1/(18\,3^{1/4})\).

The I tree has two degree-three junctions, so they partition all six original corners. In the boundary's contour tour, the connecting edge can be crossed only twice, once in each direction; hence the three occurrences of one junction are consecutive and the other three are consecutive. Normalize to \(\{0,1,2\}\), \(\{3,4,5\}\). Fixed leaves are at \(1/2,3/2,7/2,9/2\) in cyclic order \(A,B,C,D\); the connecting arcs \([2,3]\), \([5,6]\) are identified by arclength reflection. The four sides and diagonal \(AC\) are direct chords. For diagonal \(BD\), develop across the seam using the translation sending \(v_0\) to \(v_2\) and \(v_5\) to \(v_3\). The developed chord starting at \(B=s=3/2\) crosses the seam at \(s=5/2\), paired with \(s=11/2\), and reaches \(D=s=9/2\). This follows immediately in coordinates \((x,y/(\sqrt3/2))\): the translation is \((-3/2,1)\), \(B=(0,1)\), the developed \(D=(-3/2,0)\), and the seam midpoint is \((-3/4,1/2)\). The two pieces of \(BD\) have endpoints in the gaps \((B,C)\), \((D,A)\) respectively and do not cross the other chords. The squared side lengths are \(3/4,9/4,3/4,9/4\), and both diagonal squares are 3. The sphere is the double of this rectangle: pair its four metric faces on the two sides triangulated by \(AC\), \(BD\), respectively. In particular the I tree adds no competitor. This is an explicit check of the flat case already pictured in DDLOR. The Y type \((1,1,4)\) is therefore the strict global winner.
 The next sections bound the competing path family from above.

## A net for the perimeter-halving family

Use labels \(0,\ldots,5\) for the quotient representatives of the corners, \(6\) for \(X\) and \(7\) for \(Y\). The prime representative of label \(i\) lies at \(s=2t-i\bmod6\). Clip off the six corner ears, leaving a convex octagon whose cyclic list of labels (using prime representatives, and the two fixed endpoints) is
\[
 (6,0,5,4,7,3,2,1).
\]
In the order of the original six corners, the ears have quotient vertex triples
\[
(1,0,6),\quad (0,1,5),\quad (5,2,4),\quad (4,3,7),\quad (3,4,2),\quad (2,5,1).
\]
Indeed, the octagon plus the six triangles consists of consecutive subregions obtained by cutting off each single original corner, and the boundary fold exchanges the original and prime representatives exactly as specified. Triangulate the lid octagon by
\[
 (6,3,1),\quad(6,7,3),\quad(6,0,7),\quad(0,4,7),\quad(0,5,4),\quad(3,2,1).
\]
These are its six nondegenerate triangles. The opposite sides of the central parallelogram and the \(6,7\) diagonal appear here as confirmed creases, rather than an assumption. This parallels [DDLOR, Figure 30 and Lemma 9.7](https://arxiv.org/pdf/cs/0007019#page=51), which established the strip of mouth triangles for even \(n\) and conjectured the central creases. Here one shows the full actual triangulation for \(n=6\) directly; DDLOR's crease conjecture is not used.

Set \(b=1-2t,\ R=t^2-t+1,\ L=4t^2-2t+1\). The planar half-turn descends to the involution \(i\leftrightarrow i+3\bmod6,\ 6\leftrightarrow7\). The ten orbits of the 18 edge lengths are specified by their squares:
\[
\begin{array}{c|cccccccccc}
ij&01&04&05&06&07&12&15&16&25&67\\\hline
|ij|^2&b^2&3L&L&t^2&9t^2-6t+4&L&4t^2&3t^2-3t+1&b^2&4R .
\end{array}
\]
The original corners are the planar points \((\cos(i\pi/3),\sin(i\pi/3))\) for \(i=0,\ldots,5\). Interpolate along their sides to obtain the prime representatives and the two fold points, then compute the squared distances. The ears give the short sides of lengths \(b,2t,t\) and their chords; the octagon gives the remaining diagonal lengths. Thus a hull with these specified triangular facets and exact lengths realizes the entire intrinsic fold, by the face-by-face isometry and Alexandrov uniqueness.

## Reconstruction from three equations

Coordinates in this section are multiplied by \(\sqrt R\) relative to the unit-side metric. Let the half-turn negate the first two coordinates. Take \(X=(R,0,0),Y=(-R,0,0)\), \(A=0,B=1,C=2\), and the three remaining original vertices to be their half-turn images. For unknowns \(a,d,e\), write
\[
\begin{aligned}
 &p=(4t^2-3t+2)/2,\qquad j=(4t^3-5t^2+4t-2)/4,\\
 &z=\sqrt{3/4-b^2a^2},\quad c=-\sqrt{R/4-t^2e^2},\quad
 k=(e+bd)/c,\quad w=\sqrt{R(3-k^2/4)},\\
 &u=(j-t^2bad)/p,\qquad
 v=(R/2+bu/2-tba(d-a))/z,\\
 &A=(p,tba,tz),\quad B=(p+bu,tbd,tz+bv),\quad C=(bc,tbe,tz+bv+tw).
\end{aligned}
\]
Define \(P=(c,te)\), \(J(x,y)=(-y,x)\), \(W=(-b/2,ba,z)\), \(D=(u,t(d-a),v)\), and \(U=(-2P+kJP,-w)\). The three equations are
\[
\begin{aligned}
f_1&=|D|^2-R=0,\\
f_2&=\frac{R(64t^4-96t^3+116t^2-52t+23)}{16}
      -2qT+t^2T^2+p^2e^2=0,\\
f_3&=D\cdot U+R=0,
\end{aligned}
\]
Here \(q=R(4t^2-t+1)/2=p^2+bj\) and \(T=b^2ad-pke\).
The certificate also checks \(q-t^2T>0\). To see the normalization of \(f_2\), the desired radial coordinate identity is \(p+b u=-c-t^2 k e\), or \(p c=-q+t^2T\). Squaring and taking the exact common factor \(t^2\) out gives \(f_2\), by \(q^2-p^2R/4=t^2 R(64t^4-96t^3+116t^2-52t+23)/16\). Since both unsquared sides are negative, the sign check restores the original identity without extraneous solutions. Together with \(kc-e=bd\), this gives \(B_{\rm rad}=-P+tkJP\).

Now \(A-X=tW\), \(|W|^2=R\), \(B-A=bD\), \(W\cdot D=R/2\) by the formula for \(v\), and \(|A|^2=RL\). These give the two X/Y lengths of A, the X length of B, and \(AB\). The formula for \(u\) gives \(A_{\rm rad}\cdot D_{\rm rad}=j-t^2ba^2\); use \(4bj=3t^2-R(L+b^2)\) to get \(|A-\overline B|^2=3RL\), where a bar denotes the half-turn. The formulas for \(P,k,w\) give \(|C-\overline C|^2=Rb^2,\ |B-C|^2=RL,\ |B-\overline C|^2=4Rt^2\). Finally \(B-\overline C=tU\) and \(|U|^2=4R\); therefore \(A-\overline C=-bD+tU\) and \(|A-\overline C|^2=R(b^2+2tb+4t^2)=RL\) by \(f_3\). This verifies all ten edge orbits.

For \(1/4\le t\le1/2\) use an algebraically regularized \(f_3\) to avoid the vanishing factor \(b\). In presence of the first two equations and the branch sign check,
\[
t^2(w^2-z^2)=b^2\big(v^2+2t^2a^2-(t^2-3t+3)/4\big).
\]
For example, substitute \(R(1+t^2 k^2)/4=|B_{\rm rad}|^2=(p+bu)^2+t^2b^2d^2\), apply \(f_1=0\), and collect. Also \(2j+R/2=-b(2t^2-t+1)/2,\ U_y=b(e+d)\), and \(U_x=2(p+bu)-btke\). Thus the normalized residual \(f_3/b\) in the open interval equals
\[
 -\frac{2t^2-t+1}{2}-\frac u2+ta(d-a)+2u^2-utke
 +t(d-a)(e+d)-2t^2ad
 -\frac{vb\big(v^2+2t^2a^2-(t^2-3t+3)/4\big)}{t^2(w+z)} .
\]
Its denominators remain positive at the right endpoint. The left implementation uses \(f_3\) itself.

## The exact interval certificate

There are 486 adjacent dyadic intervals covering \([0,1/2]\). On each, the manifest gives a point \(x_0\) and an invertible rational matrix \(M\), and the independent replay builds a box \(B_0\) about \(x_0\). For every \(t\) in that interval, \(x\mapsto x-M f(t,x)\) maps \(B_0\) strictly into itself and has a prescribed uniform contraction norm less than one: the test uses the interval matrix \(I-MD_x f([t_-,t_+],B_0)\) and a centered mean-value enclosure of \(M f(t,x_0)\). It follows that \(f=0\) has a root in the box for each \(t\); no root obtained by the proposal routine is itself trusted. Every interval operation uses 100 fractional dyadic bits with explicitly directed integer rounding, square-root enclosures using integer square root, and exact inclusions. The replay uses the Python standard library only.

For each of the 12 proposed triangles all five other vertices lie strictly on its inward side. The code checks the resulting 60 determinant signs using the coordinate lists in §3 and common positive factors. Generally divide the \(y\)-coordinate by \(tb\) in all vertices and hence divide the signed determinant by \(tb\). Four exceptional unordered four-vertex sets, up to the half-turn, use the following factorizations to handle endpoint coalescence (the stated order is the reference order; the code applies the permutation sign):
- \((6,0,7,3)\): replace the column differences by \(tW,Y-X,t\overline W\), factor \(t^2b\), and use \(W=(-b/2,ba,z)\) with its \(y\)-entry divided by \(b\).
- \((5,2,1,4)\): use \(2b(P,0),tU,t\overline U\), factor \(2bt^2\).
- \((0,1,2,5)\): use \(bD,C-A,-2b(P,0)\), factor \(b^2t\), and divide all three \(y\)-entries by \(t\).
- \((6,0,1,5)\): use \(tW,bD,-tU\), factor \(t^2b\). The remaining determinant \(\det(W,D,-U)\) is negative in this reference order. In the first cell it vanishes at \(t=0\) exactly, and the checker verifies its derivative is strictly negative throughout the cell. For this derivative, the root of the normalized equations depends smoothly on \(t\), by the contraction bound and implicit function theorem. Compute \(x'=-M f_t+(I-MD_xf)x'\) and enclose it by the same contraction's geometric series. At \(t=0\) the branch is explicitly
\[
 a_0=\sqrt{2/3},\quad e_0=-5\sqrt6/6+\sqrt{201}/12,\quad
 d_0=-2\sqrt6/3-e_0 .
\]
It lies strictly in the first certified box. It solves the equations using \(p=R=b=1,\ c=-1/2,\ z=\sqrt3/6,\ k=4\sqrt6/3,\ w=1/\sqrt3,\ u=-1/2,\ v=\sqrt3/2\); in \(f_2\) the residual is \((48e_0^2+80\sqrt6 e_0+133)/48=0\). These values give \(U=-2W\), hence the determinant vanishes there as needed. On all later cells the strict sign is checked directly.

These are bona fide facets of the convex hull with all other vertices strictly inside the corresponding support halfspace. There can be no additional facets: a three-dimensional convex polyhedron with 8 vertices has at most \(2\cdot8-4=12\) facets. The volume is the inward-oriented determinant sum with a minus sign:
\[
V=-\frac{tb}{6R^{3/2}}\sum_{(i,j,k)\text{ a listed triangle}}
\det(V_i^\flat,V_j^\flat,V_k^\flat),
\]
where the superscript means the \(y\)-entry divided by \(tb\) and all coordinates still scaled by \(\sqrt R\). This follows from the divergence theorem (or the signed determinant formula for a triangulated closed surface). The replay checks \(V<7/40\) on all boxes; its largest rational upper enclosure is \(221837815386925640581521699545/1267650600228229401496703205376\). At endpoints the original fold is flat, regardless of interval hull tests at their factored limits. Since \((7/40)^2<1/32\), this entire family has volume strictly below the first Y gluing. This completes the proof.


## Reproducing the certificate

With Python 3 and assertions enabled, run:

    python3 verify_hexagon_optimum.py optimum-manifest.txt

 The checker uses the standard library, and all numerical proof tests use integers or exact rational arithmetic. The manifest supplies candidates only; the checker verifies coverage and each claim. Unpack the accompanying gzip manifest before running the checker. The repository records the file SHA-256 digests.

## References

1. E. D. Demaine, M. L. Demaine, A. Lubiw, and J. O'Rourke, [*Examples, Counterexamples, and Enumeration Results for Foldings and Unfoldings between Polygons and Polytopes*](https://erikdemaine.org/papers/AleksTR/), Smith College Technical Report 069, 2000, §9.1 and Table 5.
2. J. Akiyama and G. Nakamura, *Foldings of Regular Polygons to Convex Polyhedra III: Regular Hexagons and Regular \(n\)-gons, \(n\ge 7\)*; Thai Journal of Mathematics 2 (2004), 1–14; [author’s publication list](https://jin-akiyama.com/papers_eng.html).
3. M. Kano, S. Ruiz, and J. Urrutia, [*Jin Akiyama: A Friend and His Mathematics*](https://www.matem.unam.mx/~urrutia/online_papers/Akiyama-Article.pdf), Graphs and Combinatorics 23 (2007), 1–39, §3.3.
4. A. Kravatskiy, [*The Maximum Volume Folded from a Square*](https://mathnotslop.github.io/notes/unit-square-max-volume-fold/), 2026.

## AI disclosure

**AI usage:** OpenAI Dot with GPT-6.3 Astra (Max) assisted with the proof and code. **AI review:** An independent OpenAI Dot review checked the reconstruction and replayed the exact certificate.
