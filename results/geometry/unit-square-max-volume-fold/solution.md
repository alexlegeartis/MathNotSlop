# The Maximum Volume Folded from a Square (2002)

Among all Alexandrov perimeter gluings of a unit square, the maximum is attained uniquely up to square symmetry by the octahedral perimeter-halving fold specified below. The question allowing arbitrary unit-area convex sheets is not settled here.

# The optimal perimeter-halving gluing

On the unit square with bottom-left corner \(A=(0,0)\), take boundary endpoints \(X=(t,0)\) and \(Y=(1-t,1)\) and glue the two arcs at equal arclength from \(X\). Every perimeter-halving gluing has this form with \(0\le t\le 1/2\), up to a symmetry of the square. The volume is maximized uniquely in this parameter interval at \(t=t_*\), where \(t_*\) is the only root of the polynomial below in
\[
 \frac{1982901507}{7806981805}<t_*<\frac{1745324527}{6871605462}.
\]
The fold is an octahedron, and its volume \(V_*\) satisfies
\[
 0.05584679309<V_*<0.05584679310.
\]
For \(i=23,22,\ldots,0\) in this order, the integer coefficients of the polynomial are:
\[
\begin{array}{rrrr}
6073491456&-78447771648&446092406784&-1532469252096\\
3627648493056&-6356482919040&8617381877280&-9307214119616\\
8170969743264&-5912411177712&3559224089768&-1792964156040\\
757970764190&-268955676708&79913593792&-19781796844\\
4046482196&-675873801&90613687&-9511945\\
752878&-42237&1495&-25 .
\end{array}
\]

## The metric and continuity

Write the remaining corners as \(B=(1,0), C=(1,1), D=(0,1)\). The gluing is the perimeter arclength reflection fixing \(X,Y\). For \(0<t<1/2\) it identifies the four corners with, respectively,
\[
 a=(2t,0),\quad b=(0,1-2t),\quad c=(1-2t,1),\quad d=(1,2t).
\]
These letters denote planar representatives only in the construction of the crease nets. The planar half-turn \(J(p)=(1,1)-p\) descends to the metric; it swaps \(A,C\), \(B,D\), and \(X,Y\). The quotient of the disk by the arclength gluing is a sphere, as is seen by first cutting the disk along the chord \(XY\) and then gluing the two subdisks along their entire boundaries. The cone angles are \(\pi\) at \(X,Y\), \(3\pi/2\) at \(A,B,C,D\), and \(2\pi\) elsewhere. By Alexandrov's theorem there is a unique convex realization, allowing doubled planar polygons. At \(t=0\) and \(t=1/2\) the arc pairing is reflection in the diagonal \(AC\) and in the vertical midline, respectively, and the volumes are zero.

The volume is continuous on \((0,1/2)\). To see this, fix a parameter \(t_0\) there and map the square at \(t_0\) to the square at \(t\) by the piecewise-affine map on the fan from the square's center to the boundary breakpoints \(X,Y,A,a,B,b,C,c,D,d\), listed here as a set. The paired arclength subintervals are mapped linearly to paired subintervals; hence the map descends to the quotients. The fan is nondegenerate, so the map and its inverse have Lipschitz constants tending to one. It follows that the quotient metrics converge in Gromov–Hausdorff distance. Translate all convex realizations to meet the origin. They are uniformly bounded since their extrinsic diameters are at most the intrinsic diameters, which are at most \(\sqrt2\). Blaschke selection and the continuity of intrinsic boundary metrics under convex Hausdorff convergence ([AKP, Prop. 4.18], with planar limits interpreted as doubles) imply that every subsequential Hausdorff limit realizes the metric for \(t_0\). Alexandrov uniqueness and continuity of volume for convex sets give the asserted continuity. We only need this at interior parameter values.

## Two candidate nets

No a priori exhaustiveness argument for creases is needed. We will find a convex realization of a displayed net for every parameter outside a finite set. Alexandrov uniqueness then identifies it with the prescribed fold; continuity handles the finite set.

For the interval \(1/6<t<1/2\), use the triangulation **L** of the square with boundary vertex list
\[
 (A,X,a,B,d,C,Y,c,D,b).
\]
Indices start at zero. Its triangles are
\[
 (0,1,9),(1,2,6),(2,3,4),(2,4,6),(4,5,6),
 (1,6,7),(1,7,9),(7,8,9).
\]
Under the seam pairing their images are \(\{AXB,XAY,ABD,ADY,DCY,XYC,XCB,CDB\}\). They form an octahedral complex with opposite pairs \(A,C;\ B,Y;\ D,X\).

For \(0<t<1/6\), use triangulation **S**. Insert
\[
 q=((1+4t)/3,0),\qquad q'=(0,(1-2t)/3).
\]
They are paired at arclength \((1+t)/3\) from \(X\), and \(Jq,Jq'\) are paired at the opposite point on the seam. Write \(e,f\) for these two seam points, respectively. The boundary vertex list and triangles are
\[
\begin{gathered}
 (A,X,a,q,B,d,Jq',C,Y,c,Jq,D,b,q'),\\
 (0,1,13),(1,2,9),(1,9,12),(1,12,13),
 (2,3,5),(2,5,8),(2,8,9),(3,4,5),\\
 (5,6,8),(6,7,8),(9,10,12),(10,11,12).
\end{gathered}
\]
In both lists no triangle's three vertices lie on one side of the square; each triangle is noncollinear and has the given boundary order. One can check the triangulations by noting that each interior edge appears twice, the \(7\) and \(11\) interior chords respectively have no alternating pairs of endpoints, and a polygon with \(n\) boundary vertices is triangulated by \(n-3\) such chords.

After the seam pairing in **S**, the triangles \(AXe,AeD\) and \(XBe,eBD\) can be joined across \(Ae,Be\) as single triangles \(AXD,XBD\). Indeed, the isometric development across that segment of the seam maps a left-side point by \((p_1,p_2)\mapsto(2t+p_2,-p_1)\), so that \(b\mapsto B\), \(q'\mapsto q\), \(A\mapsto a\), and \(X\mapsto(2t,-t)\). The latter point and \(d=(1,2t)\) lie on a line crossing the bottom side at \(q\). Therefore \(e\) is a split point of one straight edge \(DX\), of squared length \((1-2t)^2+9t^2\). The half-turn produces the other merged triangles \(CBY,DBY\). The four remaining triangles are \(XAC,XCB,ADY,AYC\). The missing pairs are \(XY,AB,CD\).

For use in the following formulas let \(\overline{UV}\) denote the **squared** length, rather than the length, of an edge between folded points with labels \(U,V\). Reading off lengths from the two nets gives
\[
\begin{array}{lll}
 \overline{AX}=t^2,&\overline{AY}=1+(1-3t)^2,&\overline{AB}=(1-2t)^2,\\
 \overline{AD}=(1-2t)^2+4t^2,&\overline{BD}=4t^2,&\overline{XY}=1+(1-2t)^2,\\
 \overline{AC}=1+(1-4t)^2,&\overline{BX}=t^2+(1-2t)^2,&
 \overline{DX}=1-4t+13t^2.
\end{array}
\]
Each is only used in the net where it is an edge. This includes the crossed-seam edge \(DX\) just computed. The half-turn supplies the other lengths.

## A quartic for a convex octahedron

Use the vertex names \(P_\pm,U_\pm,W_\pm\), where the half-turn exchanges the signs. In **L** use \((P_+,P_-,U_+,U_-,W_+,W_-)=(A,C,B,D,X,Y)\). In **S** use \((X,Y,A,C,D,B)\). In these coordinates \(P_+P_-\) is an interior diagonal and the equatorial cycle is \(U_+,U_-,W_-,W_+\). The required squared lengths in the order
\[
 (a_0,a_1,b_0,b_1,E_a,E_b,\ell)
 =(\overline{P_+U_+},\overline{P_+U_-},
 \overline{P_+W_+},\overline{P_+W_-},\overline{U_+U_-},
 \overline{W_+W_-},\overline{U_+W_+})
\]
are
\[
\begin{array}{c|ccccccc}
 \text{L}&\overline{AB}&\overline{AD}&\overline{AX}&\overline{AY}&\overline{BD}&\overline{XY}&\overline{BX}\\
 \text{S}&\overline{AX}&\overline{AY}&\overline{DX}&\overline{BX}&\overline{AC}&\overline{BD}&\overline{AD}.
\end{array}
\]
The remaining five edge lengths follow by symmetry. Set
\[
 \begin{gathered}
r_1=E_a/4,\quad r_2=E_b/4,\quad u=(a_1-a_0)/4,\quad v=(b_1-b_0)/4,\\
w=(a_0+a_1)/2-r_1,\quad z=(b_0+b_1)/2-r_2.
\end{gathered}
\]
For \(x>0\) take coordinates with new positive variables \(a,b,c,d\):
\[
 P_\pm=(\pm\sqrt x,0,0),\quad
 U_\pm=(\pm u/\sqrt x,\ \pm a,c),\quad
 W_\pm=(\pm v/\sqrt x,\ \pm b,-d).
\]
Write \(A_y=r_1-u^2/x,\ B_y=r_2-v^2/x,\ C_z=w-x,\ D_z=z-x\). Setting \(a,b,c,d\) equal to the positive square roots of these four expressions realizes all lengths except possibly the \(U_+W_+\) edge and its half-turn image. Its equation is \(ab-cd=Q\), where
\[
 U=A_yB_y,\qquad W=C_zD_z,\qquad
 Q=(r_1+r_2+w+z-2x-\ell)/2-uv/x.
\]
For each of **L**, **S**, let \(P(t,x)\) be the primitive numerator after rational cancellation of
\[
 (Q^2-U-W)^2-4UW.
\]
It has degree four in \(x\). To select the correct sign of the roots, for \(Q\ne0\) put
\[
 R=\frac{U-W+Q^2}{2A_yQ},\qquad
 H=\frac{U-W-Q^2}{2C_zQ}.
\]
If all four radicands are positive and \(R,H>0\), this indeed gives \(R=b/a\) and \(H=d/c\): squaring either numerator using \(P=0\) verifies the positive-root equality. Subtracting \(A_yR-C_zH\) then gives \(Q\), so it also checks the edge length before any squaring. Finally put \(\Delta=(v-Ru)/x\).

The following four strict inequalities suffice for the stated octahedral faces to be the facets of the convex hull:
\[
 1+H\pm\Delta>0,\qquad R(1+H)\pm H\Delta>0.                 \tag{1}
\]
Here is a face check. Scale the first coordinate by \(1/\sqrt x\) and write \(u_0=u/x,v_0=v/x\). The plane through \(P_+,U_+,U_-\) is the graph \(1+(u_0/a)y-z'/c\) over the final coordinates \((y,z')\); at \(W_\pm\) its excess over the actual first coordinate is \(1+H\mp\Delta\). The plane through \(P_+,W_+,W_-\) is \(1+(v_0/b)y+z'/d\); at \(U_\pm\) its excess is \(1+1/H\pm \Delta/R\). On the side through \(P_+,U_+,W_+\) write the plane as \(1+\mu y+\nu z'\). Then
\[
 \nu=\frac{b(u_0-1)-a(v_0-1)}{ad+bc}.
\]
The excesses at \(U_-,W_-\) are \(2(1+\nu c)\) and \(2(1-\nu d)\). Their signs are those of \(1+H-\Delta\) and \(R(1+H)+H\Delta\), respectively. The other side exchanges the signs on \(u_0,v_0\). In each case the graph exceeds \(P_-\) by \(2\). The half-turn gives the other four supporting planes. These triangular facets are exactly those of the candidate octahedral complex. Their lengths agree with the net, so the face-by-face isometry and matching edge identifications realize the prescribed metric.

Projecting the equator onto the final two coordinates gives a trapezoid of area \((a+b)(c+d)\) containing the origin in its interior. Four tetrahedra on \(P_+P_-\), one per projected equatorial edge, have disjoint interiors and fill the octahedron: their projections are the four triangles of the fan from the origin, and in each triangle the fiber runs between its two outer facets. Their determinants give volume \(2\sqrt x(a+b)(c+d)/3\). Consequently the squared volume is the rational function
\[
 F(t,x)=\frac{4x}{9}\big(A_y+B_y+2A_yR\big)\big(C_z+D_z+2C_zH\big).      \tag{2}
\]

## Exact global comparison

The accompanying [verify.py](verify.py) runs a two-variable sign decomposition with rational arithmetic. Here are the projection rules and output needed to reproduce it. They certify more than a numerical search of the two nets.

For each \(P\) take the leading \(x\)-coefficient and include the projection \(\operatorname{Res}_x(P,P_x)\). Also take the resultants with \(P\) of all numerators and denominators of \(Q,x,A_y,B_y,C_z,D_z,R,H\), the four left sides in (1), and
\[
 D_F=\frac{P_x F_t-P_t F_x}{P_x}.
\]
Include the denominator of \(F\). Factor the nonzero projection polynomials over \(\mathbb Q\) and isolate all real roots in the relevant parameter interval. This partitions the interval into finitely many cuts and intervening open cells. On one such cell \(P(t,\cdot)\) has fixed degree and only simple roots, so its ordered real roots are continuous and cannot exchange order. Every inequality has a constant sign on each root track; the same holds for \(D_F\), which by implicit differentiation is the derivative of (2) on that track. For a rational sample of each open cell we isolate all real \(x\)-roots and certify signs by rational interval evaluation. Exactly one root passes \(x>0\), the four radicands and \(R,H>0\), and all of (1), in every cell. Since \(Q\) cannot vanish at any point of the track in the open cell by its projection, this proves that the unique true fold has the reported volume on every open cell.

The following row lists are independently reproducible from the formulas. Cutpoint decimals are only for identification; the script isolates with rational endpoints and checks root counts. Root ranks are counted starting at 0 among *all* real roots.
\[
\begin{array}{c|l|l}
 &\text{cutpoints in increasing order}&(\text{ranks};\ \operatorname{sgn}D_F)\\ \hline
 L&\begin{array}{l}.173323,\ .200041,\ .226541,\ .235909,\\
 .253991,\ .292893,\ .357796,\ .424273\end{array}
 &(2,2,2,2,2,2,2,2,2;\ +,+,+,+,+,-,-,-,-)\\[2pt]
 S&\begin{array}{l}.052821,\ .110495,\ .131925,\\
 .138955,\ .154742,\ .164339\end{array}
 &(2,2,2,3,3,3,3;\ +,+,+,+,+,+,-).
\end{array}
\]
Because the volume is positive on an open cell, the derivative signs of volume and squared volume agree. By continuity at the cuts, the volume is strictly increasing up to, and strictly decreasing after, the plus-to-minus change in each interval. The cuts for those two changes are the isolated root in the theorem and the degree-27 root in
\[
 \frac{695137875}{4229892317}<t_S<\frac{447006653}{2720021560}.
\]
Neither peak is on the discriminant or leading-coefficient locus. For the peak's rational bracket \([l,r]\), isolate the admissible \(x\)-root at \(l\), enlarge its interval by \(10^{-15}\) on each side, and check \(P(t,x)\ne0\) along both vertical sides by rational interval evaluation over \(t\in[l,r]\). There are no discriminant or leading-coefficient roots on the bracket, so the branch stays in this rectangle as far as the peak. Substitution of that rectangle in (2) is then well-defined (the interval denominator check is strict) and gives the two rational comparisons
\[
 0.05584679309<V_L<0.05584679310,\qquad
 0.04901156362<V_S<0.04901156363.
\]
The script compares their squares without using a numerical square root. It also checks the nonvanishing of the radicands, the sign tests, and \(Q\) on the peak rectangle as described in the certificate. Thus the reported maximizer is octahedral. The boundary parameters \(0,1/2\) give zero, and continuity across \(1/6\) completes the comparison, proving the theorem.


# The remaining square gluings

## Completeness of the reduction

By the classification of square gluing trees [ADO, §2, Figs. 3, 5–8, 11 and 14], any square gluing is a path (the perimeter-halving family), a Y, a tree with two degree-three junctions, or a tree with one degree-four junction. The glued angle at a junction of degree three is at most \(2\pi\), so at least two distinct square corners occur there; with exactly two corners the junction is flat. A degree-four junction consumes all corners and is flat. The trees with a degree-four junction or two degree-three junctions therefore have at most four cone vertices, all at leaves. In the latter case both junctions have exactly two corners because there are only four corners in all.

In a Y gluing with three corners at the junction, the remaining corner is a leaf: the gap between two successive junction occurrences through the remaining corner has length 2, with that remaining corner at its midpoint. Thus there are again at most four vertices. If a Y junction has two opposite corners, then the third occurrence lies on one of the two perimeter arcs between those corners; the other arc has midpoint at another corner, again a leaf. This gives at most four vertices because the junction is flat. The only possible non-path gluing with five vertices is therefore a Y with two adjacent corners at its flat junction. The calculations below cover every such Y gluing, whether or not some of the resulting folded faces are coplanar.

Normalized arclength \(s\) runs counterclockwise along the square's boundary, \(A\) at 0, \(B\) at 1, \(C\) at 2 and \(D\) at 3. By square symmetry we take the two corners at the junction to be \(A,B\). If the third occurrence of the junction is at \(s=k\in(1,4)\), the three boundary arcs with endpoints at \(0,1,k,4\) fold independently about their respective midpoints. Indeed each arc traces its own Y branch out and back, and hence the only pairing on it is the normalized arclength reflection. The symmetry exchanging \(A,B\) sends \(k\) to \(5-k\), so it suffices to take \(1<k\le5/2\). At \(k=2\) there are three corners at the junction and no new five-vertex case. We call \(k=1+t,\ 0<t<1\), the same-branch family, and \(k=2+t,\ 0<t\le1/2\), the opposite-branch family. In their interiors the nonflat vertices are \(M,N,P\) (the leaves, midpoints of the three arcs) and \(C,D\).

A convex tetrahedron of surface area \(S\) has volume \(V\) satisfying \(V^2\le S^3/(216\sqrt3)\). For completeness let \(n_i\) be its four outward facet area vectors, \(a_i=|n_i|>0\), so \(\sum n_i=0\), \(\sum a_i=S\), and the absolute determinant \(d\) of any three equals \(9V^2/2\) by the cross-product formula for the three faces at one vertex. The positive matrix \(G=\sum n_i n_i^\top/a_i\) has trace \(S\), and by Cauchy–Binet,
\[
 \det G=d^2 S/\prod_i a_i\le(S/3)^3.
\]
The bound follows from \(\prod_i a_i\le(S/4)^4\). Since a gluing has area 1, all at-most-four-vertex cases have volume \(<53/1000\); planar doubles have zero volume.

## Geodesic graphs for the Y cases

Indices start at zero and refer to the following cyclic boundary lists. The letters \(C',D'\) denote the seam mates of \(C,D\); \(Q\) is the third representative of the junction. Coordinates are in the original square.
\[
\begin{array}{c|cccccccccc}
\text{same}&A&M&B&N&Q&C&D'&P&D&C'\\
& (0,0)&(1/2,0)&(1,0)&(1,t/2)&(1,t)&(1,1)&(1-t,1)&((1-t)/2,1)&(0,1)&(0,1-t)\\[1pt]
\text{opp.}&A&M&B&C'&N&C&Q&D&P&D'\\
& (0,0)&(1/2,0)&(1,0)&(1,t)&(1,(1+t)/2)&(1,1)&(1-t,1)&(0,1)&(0,1-t/2)&(0,1-t).
\end{array}
\]
The arc pairings follow by reflection along the three subintervals specified above.

The first three graphs share these seven chords, allowing a chord to lie on a side:
\[
 13,\ 17,\ 19,\ 35,\ 36,\ 79,\ 78 .
\]
The differing pairs of edges in their net are tabulated below. A symbol \(ij\) means the straight segment between boundary indices \(i,j\); a symbol \(NP\) or \(MP\) in the final column means the developed segment specified below.
\[
\begin{array}{c|l|l}
\text{net}&\text{opposite pair (omitted edge)}&\text{additional edges}\\ \hline
 \text{same1}&MD&37,\ 56\\
 \text{same2}&NP&16,\ 56\\
 \text{same3}&CD&16,\ NP.
\end{array}
\]
The opposite-branch net has missing pair \(CD\) and edges
\[
 14,\ 13,\ 19,\ 48,\ 45,\ 49,\ 85,\ 87,\ MP .
\]

In **same3**, develop across the seam pairing \(CD'\) on the top side with \(C'D\) on the left side. The orientation-preserving planar isometry
\[
 (x,y)\longmapsto(2-t-y,\,1+x)
\]
takes \(C'\mapsto C\) and \(D\mapsto D'\) and the left-side interior to the outside of the top side. It takes \(P\) to \((1-t,(3-t)/2)\). The segment from \(N\) to this developed \(P\) crosses the top side at abscissa \(1-t(2-t)/(3-2t)\), strictly between \(1-t\) and \(1\). Its mate on the left side is strictly between \(C'\) and \(D\). In the original square the two pieces are the chords from \(N\) to that top point and from \(P\) to the mated left point. The edge has squared length
\[
 |NP|^2=t^2+(3-2t)^2/4.
\]
In **opp.**, the seam pairing \(QD\) on the top side with \(AD'\) on the left is developed by
\[
 (x,y)\longmapsto(y-1,\,1-t-x).
\]
This sends \(Q\mapsto A\), \(D\mapsto D'\), and \(P\) develops to \((-t/2,1-t)\). The segment from \(M\) to that point crosses the left side at ordinate \((1-t)/(1+t)\) strictly between \(0\) and \(1-t\); the mate is strictly between \(Q,D\) on the top side. The two original chords join \(M\) to the left point and \(P\) to its mated top point. Its squared length is
\[
 |MP|^2=(1+t)^2/4+(1-t)^2.
\]

These are embedded graphs on the metric sphere. For the straight chords the cyclic lists show there are no alternating endpoints, with only prescribed shared endpoints. In **same3** the additional chord ends lie in the gaps \((5,6)\) and \((8,9)\) on the two sides, joined to \(3\) and \(7\), respectively; in **opp.** they lie in the gaps \((9,0)\) and \((6,7)\), joined to \(1\) and \(8\), respectively. These additions also have no alternating endpoints. The only direct segments along the boundary are \(35,78\) and, when present, \(56\) in the same-branch lists, and \(45,87\) in the opposite-branch list. Their interiors do not overlap one another, their seam mates, or an endpoint of any transverse chord; the seam mate of each is read on its reflected arclength subinterval. In particular \(35\) in the same-branch case traverses the flat junction \(Q\), remains straight in the \(Q\)-sector of angle \(\pi\), and the other two sectors have sum \(\pi\). It is a local geodesic there. The two developed paths match the gluing in opposite half-planes and are local geodesics too. Thus no selected edge passes through an unintended cone vertex, and no extra crossings appear on passing to the metric quotient.

After collapsing \(C'\sim C,D'\sim D\), each list is exactly a \(K_5\) missing the designated edge. Such an embedding triangulates the sphere (nine edges, five vertices; it is a simple, three-connected graph, and Euler gives six faces). Its open triangular regions have a flat metric and no internal cone vertices. A flat disk with three geodesic sides and no internal cone points is a Euclidean triangle: Gauss–Bonnet gives total corner angle \(\pi\) and hence all three are less than \(\pi\); development gives the Euclidean triangle, and its local isometry has degree one since it maps the boundary once around that triangle. Consequently, if the nine specified lengths have a convex Euclidean triangular bipyramid realization with the missing pair as apices, it realizes the Alexandrov metric.

## Exact finite sign test and the volume bound

Let \(a,b,c\) be the three base vertices and let \(i,j\) be the missing pair. Use \(L_{uv}\) for the squared length of the link \(uv\) obtained from the net. With base vectors \(b-a,c-a\), the Gram matrix \(G\) has diagonal \(L_{ab},L_{ac}\) and off-diagonal \((L_{ab}+L_{ac}-L_{bc})/2\). Put \(d=\det G\) and
\[
 r_v=\frac12(L_{av}+L_{ab}-L_{bv},\ L_{av}+L_{ac}-L_{cv})^\top .
\]
The barycentric coordinates of the projection of apex \(v\) onto the base plane have last two entries given by \(G^{-1}r_v\) and first entry one minus the sum. Denote these three entries by \(p_{v,m}\). At \(d>0\), the height squares of the apices are \(H_v=L_{av}-r_v^\top G^{-1}r_v\). If \(H_i,H_j>0\), choose the apices on opposite sides of the base plane. Their segment crosses the interior of the base triangle exactly if all three expressions
\[
 p_{i,m}\sqrt{H_j}+p_{j,m}\sqrt{H_i}
\]
are positive. This ensures the convex hull is the union of the two tetrahedra with the common base, with the six required facets. The signs in this test follow from signs of \(p_{i,m},p_{j,m}\) and \(p_{i,m}^2H_j-p_{j,m}^2H_i\): for two opposite coefficient signs, compare squares. Thus the entire test uses signs of rational functions of \(t\).

Write \(E_i=dH_i,E_j=dH_j\); the squared volume is \((E_i+E_j+2\sqrt{E_iE_j})/36\). Its being \(<1/400\) is equivalent, for positive heights and determinant, to positivity of both
\[
 B=\frac9{100}-E_i-E_j,\qquad B^2-4E_iE_j .
\]
All the polynomials tested are supplied by these formulas and the tables. The short [verify_y.py](verify_y.py) isolates all roots of their numerator and denominator factors in the two parameter intervals, checks the full counts by Sturm, and evaluates signs at a rational sample of every open cell. There are 17 cells for the same-branch family and 3 for the opposite-branch family. Each cell has a convex net satisfying the volume bound. The selected nets in the same-branch case are in order **same1**, **same2**, **same3** with changes at approximately 0.561553 and exactly 3/4, and the single opposite-branch net works on its entire open interval after excluding the cuts. No numerical root approximation enters the checks.

The quotient metrics are continuous within each family by the fan of affine maps in the continuity argument for perimeter halving: include \(A,B,C,D,Q,M,N,P,C',D'\) as breakpoints; the circular order is fixed within each family and paired subintervals map linearly to paired subintervals. This also handles \(t=1/2\) of the opposite family by coming from the left (the breakpoints are distinct at that endpoint). Thus at the finitely many missing cells or included endpoint the volume is at most \(1/20\). The omitted \(k=2\) is a tetrahedral case and the degenerate Y with coincident junction occurrences belongs to the already classified path or collapsed-tree case. All non-path square gluings have therefore been bounded strictly below the perimeter-halving optimum, proving the upgrade.


# References

- [ADO03] Rebecca Alexander, Heather Dyson and Joseph O'Rourke, *The convex polyhedra foldable from a square*, JCDCG 2002, LNCS 2866 (2003), 38–50, [DOI 10.1007/978-3-540-44400-8_5](https://doi.org/10.1007/978-3-540-44400-8_5), [author manuscript, §4](https://www.science.smith.edu/~jorourke/Papers/sq.pdf#page=14). This source records the original question and the numerical answer, and describes reconstruction using an unknown internal diagonal (§3).
- Joseph O'Rourke, [TOPP Problem 62: Volume Maximizing Convex Shape](https://topp.openproblem.net/p62), 26 August 2005 revision and bibliography. The varying-input version is not resolved here.
- [AKP] Stephanie Alexander, Vitali Kapovitch and Anton Petrunin, [*Elements of Alexandrov geometry*](https://anton-petrunin.github.io/alexandrov/alexandrov.pdf#page=44), Theorems 4.11 and 4.13, and Proposition 4.18. Alexandrov existence and uniqueness and the convex convergence argument are external inputs.