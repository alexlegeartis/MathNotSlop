# The Minimum Number of Nonconvex Faces of a Hexagonal Torus

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Grünbaum and Szilassi proposed six as a lower bound on the number of nonconvex faces in a polyhedral hexangulation of the torus. The sharp bound is four. A triangular tunnel through a convex polytope attains it with nine faces. For the lower bound, the negatively oriented triangles of the spherical normal map must cover the sphere. A local calculation with sign certificates leaves one pattern: three disjoint hexagons, each with two opposite reflex corners. Sending the intersection of their supporting planes to infinity turns the pattern into an impossible arrangement of graphs over a triangle.

## 1. Statement

We follow Grünbaum and Szilassi [1, pp. 21–22]. A hexagonal torus here is a polyhedral surface in $\mathbb{R}^3$, homeomorphic to a torus, with simple planar hexagonal faces without straight angles. Adjacent faces are not coplanar, the faces at a vertex form one circuit of length at least three, and each connected component of the intersection of two faces is an edge or a vertex of both. The last condition is called *acoptic*; it does not require the intersection to be connected.

**Theorem 1.** Every such torus has at least four nonconvex faces. Equality is possible with nine faces, even when all face planes are distinct and pairwise face intersections are connected or empty.

This determines the optimum in place of the proposed bound of six [1, Conjecture 5.7, p. 33]. Nine-face examples as such were already known [1, Proposition 5.1]; see also [2]. The calculation in the lower bound is independent of the total number of faces. Sections 2–3 give its geometric and combinatorial reductions. Section 4 rules out the remaining pattern without computation. Section 5 gives the example independently of the lower bound.

## 2. Normal triangles

Suppose that at most three faces are nonconvex. Euler's formula and $2E=6F$ give $V=2F$. Hence every vertex is trivalent. In particular the three incident planes have independent normals: otherwise their pairwise intersection lines through the vertex would coincide.

Glue unit equilateral triangles in the dual map. This gives a flat torus, since each vertex has six corners. The universal cover develops isometrically to the Euclidean plane: it is complete, simply connected and flat. Deck transformations are orientation preserving and act freely, hence are translations. The dual map therefore comes from the triangular lattice modulo a rank-two period lattice $\Lambda$. Its six steps in cyclic order are

$$
 D=((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)).
$$

There is no loop, since each polygon is simple and each edge separates two faces. If a neighbor were repeated, transitivity of the abstract lattice quotient would give every face two edges in a common line, the line of intersection with that neighbor's plane. A convex face without straight angles cannot have such edges. There are at least four faces: by the divergence theorem the outward normals have area-weighted sum zero and span three-space. For the latter assertion test the field $x\mapsto(x\cdot w)w$ for any unit vector $w$ orthogonal to the proposed span; its flux would vanish despite its unit divergence. Thus repetition would contradict our assumption. Equivalently there is no nonzero period of graph length at most two.

Perturb the oriented face planes independently by sufficiently small amounts, replacing each vertex by the intersection of its three planes. All incidences, signs of turns and dihedrals, and embeddedness persist. Indeed, triangulate the original faces by diagonals. The piecewise affine displacement on this finite embedded triangulation has Lipschitz constant tending to zero in the ambient distance: for meeting simplices one uses the fixed angle bound away from their common subsimplex, and disjoint simplices have positive distance. There are no repeated triples of labels, since each pair of neighbors occurs at most once in a face circuit. We may therefore assume that all triples of normals are independent and no four planes concur. The few further generic choices below are also open dense conditions.

Write $n_i$ for the unit outward normal of face $i$ and $s_{ij}=+1$ or $-1$ as its edge with $j$ is convex or concave, respectively, from the bounded solid. Orient each polygon with interior on the left as seen from outside. The side with $j$ has direction $s_{ij}(n_i\times n_j)$. At a corner where $j$ precedes $k$, the sign of the turn is

$$
 s_{ij}s_{ik}\,\chi(i,j,k),\qquad
 \chi(i,j,k)=\operatorname{sgn}\det(n_i,n_j,n_k).
$$

The order $(i,j,k)$ is an oriented dual triangle. At most one corner at the vertex is reflex: two link arcs longer than a semicircle would both contain the antipode of their common endpoint, contrary to embeddedness. Multiplying the three turn signs shows that

- an ordinary vertex has $\chi=+1$ and three equal edge signs;
- a vertex with a reflex corner in $i$ has $\chi=-1$ and $s_{ij}=s_{ik}=-s_{jk}$. We call this a *mixed* triangle, with minority edge $jk$.

**Lemma 2.** Map each oriented dual triangle to the sphere by normalizing the affine interpolation of the outward normals at its vertices. The signed degree is zero. The images of the mixed triangles cover the sphere.

*Proof.* Take a unit vector $v$ off the great circles of the edges of the normal map and such that height in direction $v$ is distinct at all vertices. These directions are dense. The local degree at a point over either direction is the determinant sign of its triangle. At a vertex let $c$ be the number of crossings of its spherical link by the great circle perpendicular to $v$. The indices $1-c/2$ sum to zero. Indeed, after triangulating the faces, each small triangle contributes one crossing at its middle-height vertex, and $V-F_{\rm tri}/2=0$.

At an ordinary vertex the link has three short arcs. Its index is one if all three outgoing edges have the same height sign, and zero otherwise. At a mixed vertex let $u$ be the outgoing edge opposite the reflex face, and $w,w'$ the two edges of that face. The long arc between $w,w'$ crosses twice when their signs agree and once when they differ. Thus the index is $-1$ exactly when $w,w'$ have equal signs opposite to $u$, and zero otherwise.

These are precisely the signed contributions at $v$ and $-v$ combined. In fact expand $v$ in the three normals. Dotting with the outgoing edge opposite a face isolates the corresponding coefficient. At an ordinary vertex the three isolating factors have the same sign. At a mixed one the factor for $u$ has the opposite sign from the other two: in a convex corner the outgoing edge has scalar product of sign $-s$ with the normal across the other side of that corner, whose dihedral sign is $s$. Applying this in the two convex corners gives the assertion. Hence the three coefficients have a common sign exactly in the nonzero-index cases. This proves that twice the degree is zero.

A global maximum of the height is an ordinary vertex with convex dihedrals. A reflex sector cannot maximize such a height, and a concave dihedral gives a local solid not contained in any supporting half-space at the vertex. At this maximum $v$ is a positive combination of the outward normals. Degree zero now forces a mixed triangle over $v$. Its image is closed, and there are finitely many mixed triangles, proving coverage everywhere. ∎

**Lemma 3.** At least one of the nonconvex faces has exactly two reflex corners.

*Proof.* A hexagon has at most three reflex corners by total turning. If it has one or three, the sum of their excesses over $\pi$ is strictly less than $\pi$: for three, the three positive turns sum to less than $3\pi$. On the projective circle of planar height directions, of length $\pi$, a reflex corner of angle $\pi+\delta$ is an extremum on the polygon boundary on a set of length $\delta$. Thus a nonempty open set of directions avoids all such extrema on the face.

If every nonconvex face has one or three reflex corners, avoid these extrema on up to two faces at once. For two, choose admissible planar linear forms nonzero on the common line direction, scale them to agree there, and extend to a linear form on space. A further small adjustment makes the height generic. At most one other nonconvex face remains. On a simple polygon the number of convex extrema minus the number of reflex extrema is two, by counting the turns of the edge directions through the two horizontal directions. The remaining face can thus have at most one reflex extremum: this is immediate for one reflex corner, and for three there are only three convex corners. There is at most one negative index, whereas the maximum and minimum both have positive index. This contradicts the index sum. ∎

## 3. The finite reduction

**Lemma 4.** If at most three faces are nonconvex, there are exactly three, pairwise nonadjacent. With suitable labels their complete neighbor lists in cyclic order are

$$
\begin{array}{c|rrrrrr}
0&3&4&5&6&7&8\\
1&5&9&10&11&12&6\\
2&10&13&3&8&14&11 .
\end{array}
$$

The mixed triangles are precisely the two triangles on each of the three edges

$$
  (3,8),\qquad (5,6),\qquad (10,11)
$$

of the dual. Each such edge is the minority edge of both triangles. All other edges have one common sign, opposite to that of these three edges.

*Proof.* We give the exhaustive reduction, with files `verify.py` and `proofs.jsonl.gz` for the finite sign calculation. The computation only excludes patterns; it never asserts realizability on the basis of sign conditions.

*Locality.* Work modulo two. The sum of the minority edges is the boundary of the sum of the dual triangles with negative majority sign: at any edge, its own sign cancels in the comparison of the two majorities. In particular the sum is a cycle of zero homology class. Call nonconvex faces centers. Join centers at lattice graph distance at most two. An isolated center is impossible, since its minority edges would give a nonempty collection of at most three sides of its six-cycle, disjoint in vertices from the other minority edges. Such a collection has nonzero boundary. For at most three centers, the graph is therefore connected and has a vertex adjacent to all others.

Take that center as origin. All centers are in the radius-two ball, and their neighbors in the radius-three ball. Retain these labels and, for each, all six neighbors with missing labels replaced by a blank. Identifications and these adjacencies depend only on periods of length at most seven, with length

$$
 \|(a,b)\|=\max(|a|,|b|,|a-b|).
$$

If there are two independent such periods, their absolute determinant is at most $49$ (maximize on the vertices of the two hexagonal balls). Thus the index of $\Lambda$ is at most $49$. Enumerate all bases $(w,0),(b,h)$ in Hermite normal form with $w,h>0$, $wh\le49$, $0\le b<w$. In rank one among the short periods it suffices to take their shortest generator $v$ and adjoin $(0,100)$ if $v_1\ne0$, or $(100,0)$ otherwise. No combination using the added period nontrivially has length at most seven, by its determinant with $v$. In rank zero use $20\mathbb{Z}^2$. These padded lattices reproduce local data only.

For the homology test decompose the mod-two cycle of minority edges into directed circuits and sum their step vectors to obtain $w_0$. Changing the traversal only changes this sum by an element of $2\Lambda$. A zero class requires $w_0\in 2\Lambda$, by lifting the circuits. There are at most nine steps, so membership of $w_0/2$, if integral, needs only periods of length at most four. This information is retained with every patch.

*Enumeration.* The functions `maps` and `patches` remove repetitions under the twelve symmetries of the step hexagon and relabeling the centers. Reversing the chosen cyclic order can be realized by reflecting space. For each center choose one to three reflex corners, with at least one center having two by Lemma 3. Retain distinct mixed triangles, checking boundary parity and homology as above. Starting with sign $+$ on the first edge at the origin, propagate signs around every listed face. The sign changes between consecutive edges exactly at a mixed triangle whose reflex corner is in another face. Blanks hide no mixed triangle, since each such triangle has a center and both its other labels lie in that center's ring. Check consistency at every shared edge. The listed graph is connected, so the result is unique up to simultaneous reversal.

If two convex neighbors of a face are themselves neighbors, their signs against the face must agree: otherwise they lie in opposite half-spaces of its plane and their common edge lies in that plane, violating independence of the three normals. This last filter ends `patterns`. Either choice of overall sign is covered: the normal tests below use only sign products, and in the affine tests we can reverse all four-plane determinants along with all edge signs. For example, negate the constant terms in the plane equations while keeping their normal vectors.

*Necessary sign conditions.* Use alternating signs $\chi$ for all triples of labels, and $\widehat\chi$ for determinants of four plane rows $(n_i,b_i)$, writing $f_i(x)=n_i\cdot x+b_i$. The extra row $\infty=(0,0,0,1)$ satisfies $\widehat\chi(i,j,k,\infty)=\chi(i,j,k)$. The class `Signs` imposes the following tests.

**1.** At all listed corners prescribe $\chi$ by Section 2. The side directions in face $i$ have pairwise determinant signs

$$
     R_i(j,k)=s_{ij}s_{ik}\chi(i,j,k).
$$

For any cyclically ordered triple of known sides of a convex face, at most one of the three successive determinant signs is negative. For a full ring the directions must wind once by the turning theorem. To count the winding, use a ray immediately after side direction $0$ of that ring. A positive turn out of direction $0$ contributes $1$, a negative turn into it contributes $-1$. For other successive directions $a,b$ with turn sign $t$, count $t$ if $R_i(0,a)=-t$ and $R_i(0,b)=t$. Here $0$ refers to a local position, not the face label.

**2.** Test Lemma 2 at $-n_q$ and near $n_q$ for each listed label $q$. For a nonincident triangle $(a,b,c)$, membership of $n_q$ is given by positivity of all three signs $\chi(a,b,c)\chi(q,u,v)$ for cyclic sides $(u,v)$; reverse them for $-n_q$. No incident triangle contains $-n_q$. At $n_q$ the incident mixed triangles give tangent sectors between projected normals $n_x,n_y$, ordered so that $\chi(q,x,y)=-1$. Test rays immediately on both sides of each sector endpoint $n_h$ and in the opposite direction. A sector not having that endpoint contains the test at sign $\epsilon=\pm1$ precisely when

$$
 \epsilon\chi(q,x,h)=\epsilon\chi(q,h,y)=-1 .
$$

At its own endpoint only the inward side is included, never the opposite direction. A covering nonincident mixed triangle also suffices. These are necessary tests on a finite set of directions; no sufficiency is assumed.

**3.** For both determinant systems, with a common ordered prefix $I$ of length two less than the rank, the three signs

$$
 [Iab][Icd],\qquad -[Iac][Ibd],\qquad [Iad][Ibc]
$$

cannot all agree, by the Grassmann–Plücker identity. Brackets denote the appropriate alternating signs. All labels here are distinct.

**4.** At the vertex $p$ of planes $a,b,c$ the sign of $f_h(p)$ for a fourth plane is
$\chi(a,b,c)\widehat\chi(a,b,c,h)$ by elimination. For a convex face $i$ at $p$ this must be $-s_{ih}$ for every listed neighbor $h$ of $i$ not at $p$. For any two nonconsecutive sides of a center, exclude simultaneous strict straddling of the other side's line by the two pairs of endpoints. It would give a crossing in the face.

The implementation adds these clauses in stages: normal and coverage tests, rank-three determinant identities, convex support, simplicity, and rank-four identities. It sets aside the precise pattern in the statement by `exceptional` before doing the sign tests. For that pattern the edge signs propagate to the entire surface: at every ordinary vertex they are equal, and at each mixed vertex the two majority edges are already incident with a center. Connectedness gives the assertion.

*Certificate.* The counts are $159$ short-period types, $146$ two-center and $985$ three-center patches, and $2188$ sign patterns. Their dispositions are

$$
\begin{array}{lr}
\text{normal and coverage tests}&1473\\
\text{rank-three identities}&681\\
\text{convex support alone at the next stage}&0\\
\text{simplicity}&21\\
\text{rank-four identities}&7\\
\text{pattern in the statement}&6 .
\end{array}
$$

Each of the $2182$ exclusions has a separate reverse unit propagation certificate. Run `python3 verify.py` without optimization. The checker needs only the Python standard library. It regenerates the clauses up to the specified stage, checks each proposed extra clause by assuming its negation and deriving a contradiction by unit propagation, and finally verifies the empty clause in the same way. The optional solver used to find the certificates is not needed to check them. ∎

## 4. Three supporting walls

We now dispose of all six cases left by the calculation at once. Call the three nonconvex faces *walls*, and the three primal edges dual to the minority edges *creases*. Each pair of walls is joined by a crease whose endpoints are reflex corners on the two walls.

**Lemma 5.** All three walls are supporting. The creases are concave dihedrals and all other edges are convex dihedrals.

*Proof.* Fix wall $A$. At a generic direction sufficiently close to $n_A$ the incident triangles of the normal map have total signed multiplicity one. Indeed their tangent sectors count the winding of the six projected neighbor normals about $n_A$. All six edge signs there agree, so these directions are obtained by a fixed quarter turn from the polygon's edge directions. The winding is one, even with the two reflex corners.

Among mixed triangles not incident to $A$, at most one covers any such direction. In fact the two mixed triangles on the same minority edge have disjoint image interiors: they have the same orientation sign and traverse the common edge oppositely, hence lie on opposite sides of its great circle. For either crease ending at $A$, the triangle at its other end therefore misses a neighborhood of $n_A$. Only the pair on the third crease remains.

The total degree is zero. Consequently one nonincident mixed triangle and no nonincident ordinary triangle cover the direction in question. A global maximum must occur at an ordinary vertex on $A$. Passing to the limit shows that $A$ supports the solid. The maximizing vertex has convex dihedrals, so the common edge sign off the creases is positive. ∎

Label the walls $1,2,3$ afresh and write their inward affine defining forms as $x_1,x_2,x_3\ge0$. They are independent affine coordinates. The solid meets each supporting plane precisely in its wall: only vertices of that wall can be in the plane by genericity, and the surface outside the wall meets its plane only along its sides and vertices. Indeed an off-wall edge joining wall vertices would have the same triple of planes at both ends, contrary to their independence. In particular the solid meets no two wall planes at once. Put

$$
 y_i=\frac{x_i}{x_1+x_2+x_3},\qquad z=\frac{1}{x_1+x_2+x_3}.
$$

This projective change is regular on the solid, preserves straight segments and local convexity, and puts it over the triangle $\Delta=\{y_i\ge0,\ \sum y_i=1\}$. Write $i$ also for corner $y_i=1$. Wall $i$ lies over the side opposite $i$. Every other face is a graph of an affine function of $y$, since its old plane avoided the intersection of the three wall planes. Call a face *upper* or *lower* according as its outward normal has positive or negative vertical component. We may assume the six vertices on each wall have pairwise different projected coordinates along its side: equality is avoided by moving a nonwall plane at one vertex but not the other.

Denote by $E_i$ the crease joining the two walls other than $i$. Write $e_i$ for its projection, a chord cutting off corner $i$ of $\Delta$.

**Lemma 6.** Each crease $E_i$ joins an upper face with plane $z=u_i(y)$ to a lower face with plane $z=d_i(y)$. The affine function $u_i-d_i$ vanishes on $e_i$ and is positive toward corner $i$. On each wall the two sides at the endpoint of $E_i$ run away from corner $i$ in projection.

*Proof.* Repeat the multiplicity argument of Lemma 5 after the projective change. It uses only independence at incident triples, not general position of the three wall normals. In particular the horizontal outward normal to wall $i$ is covered, by taking a limit, by a mixed triangle at one end of $E_i$. That end is on a wall $j\ne i$. The two wall normals are nonparallel and the other two normals in the triangle are nonhorizontal. Their vertical components must cancel with positive multipliers. This gives the claimed upper and lower labels.

Use $-\nabla y_i$ and $-\nabla y_j$ as the two outward horizontal normals, taking gradients in the affine base plane. The other normals are proportional to $(-\nabla u_i,1)$ and $(\nabla d_i,-1)$. The cone containment therefore gives

$$
   -\nabla y_i=-t\nabla y_j+\lambda\nabla(d_i-u_i),
   \qquad t\ge0,\quad \lambda>0 .
$$

The affine function $-y_i+t y_j$ is strictly smaller at corner $i$ than on the chord. Its difference from $\lambda(d_i-u_i)$ is constant. This proves the sign assertion. Locally along a concave crease the missing sector is $u_i(y)<z<d_i(y)$. On either end wall its two bounding sides thus run away from $i$. Equivalently, the two convex incident faces project on the side of the chord where $u_i<d_i$. ∎

### 4.1 The six graphs

Consider components of upper faces joined along edges, and similarly of lower faces. Use their closures, so that upper and lower components can share edges. For clarity a component will mean the whole patch of faces, not a single plane.

**Lemma 7.** Each component projects one-to-one onto a convex polygon. Its height is concave for an upper component and convex for a lower component. There are exactly three components of each kind, denoted $U_i,D_i$ according to the crease $E_i$ they contain.

*Proof.* Projection on each component is locally one-to-one with locally convex image. At an ordinary vertex this follows by projecting the local convex solid cone and taking its upper or lower graph; the same argument applies along convex edges. At a crease, including its endpoints, there is only one incident face of either kind, and it is convex. At trivalent vertices any two incident faces share an edge. These observations also show that components of the same kind are disjoint.

Give a component the path metric obtained by measuring lengths in projection. It is a finite compact polygonal length space. Between any two points take a shortest path, which exists by compactness. In each of the local charts it projects to a straight segment, so its whole projection is straight without reversal. This proves convexity and injectivity. The height assertion follows from local concavity or convexity along segments. In particular, on an upper component every incident face plane bounds the height from above; for a lower component it bounds it from below.

On a wall over side $ij$ the two reflex corners are opposite in its hexagonal circuit. By Lemma 6 both are local extrema in the horizontal coordinate. Thus the other four corners are also extrema, by the planar turning count in Lemma 3. Wall edges alternate between meeting an upper and a lower face: in a fixed orientation the direction of motion along side $ij$ determines which kind. The four edges from the reflex corners, called arms, meet the two faces at $E_i$ and the two at $E_j$. The two remaining edges, called bridges, link the two upper arms and the two lower arms, respectively. The bridge between upper arms meets a lower face, and conversely. Thus upper components touch the wall in three disjoint edges. These edges may overlap in projection, but not in space. By injectivity and convexity each component meets the wall in at most one such interval. It follows that the three upper components containing the three creases are distinct. The same holds for the lower ones.

A component with no wall contact is impossible. Its entire polygon boundary would consist of an ordinary fold cycle between upper and lower patches. At a vertex off the walls where the signs of the vertical components differ, exactly two such fold edges meet, and the opposite component stays the same by trivalence. The cycle would therefore be the whole boundary of that other disk as well. Gluing the two disks leaves no other faces in the connected surface.

Suppose an extra upper component exists. It can touch a wall only in a bridge. On side $ij$ this bridge links the lower arms of $D_i,D_j$. Follow the ordinary fold arc from its $D_i$ end. The opposite component stays $D_i$, and the arc must terminate on another bridge of the extra component, at the other lower arm of $D_i$ on side $ik$ (where $k$ is the remaining index). Indeed the endpoints of every ordinary fold arc at a wall are arm–bridge junctions, and a bridge on the lower side would require an upper arm. Following the other arc gives the bridge on side $jk$ as well.

This is incompatible with the boundary order of a convex projected polygon. On side $ij$ read from $i$ to $j$, the bridge between lower arms has its $D_j$ end first and its $D_i$ end second: the $D_i$ arm runs rightward from its reflex tip to a local maximum, and the $D_j$ arm leftward to a local minimum. Thus the endpoint labels on the three successive bridges in boundary order are

$$
          (j,i),\quad (k,j),\quad (i,k).
$$

Between consecutive bridges there is just one ordinary fold arc, whose endpoint labels must be equal. This contradiction excludes extra upper components and, by reflection, extra lower ones. The bridge on side $ij$ of either kind therefore belongs to the component of that kind labeled $k$. ∎

### 4.2 The wall order

Use $U_i(y)$ and $D_i(y)$ also for the two graph heights where defined. By the supporting-plane property and Lemma 6,

$$
  U_i(y)\le u_i(y)\le d_i(y)\le D_i(y) \tag{1}
$$

on the intersection of their projections. Indeed both projected polygons lie on the side of the chord $e_i$ away from $i$. The middle inequality is strict off that chord.

**Lemma 8.** The corners can be labeled in cyclic order so that for each cyclic triple $(i,j,k)$ the two endpoints of $e_i$ satisfy

$$
             u_j>u_i=d_i>d_k . \tag{2}
$$

Also $u_i(i)>u_j(i)$, where evaluation at a corner refers to the affine extensions.

*Proof.* At a generic base point in the interior of $\Delta$ the number of upper graphs present equals the number of lower ones: on the vertical line the solid consists of intervals entered at lower and left at upper graphs. Here generic excludes projections of edges. The same alternation holds on an open wall side away from projected wall vertices, using the planar polygon of the wall. Call $U_i,D_i$ together a complete pair when both are present. If there are any graphs, they cannot all be complete pairs, since the sum of the upper heights would then be less than the sum of the lower heights by (1).

The intersection of the interiors of the two projections for $U_i,D_i$ is convex, nonempty and approaches the whole chord $e_i$; both polygons have $e_i$ as a side and lie on the same side of it. Throughout this intersection, at generic points there is exactly one extra upper graph and one extra lower graph, with different labels, say $U_j,D_k$. Indeed with one or three graphs of each kind, or with a second complete pair, all would be complete pairs. By alternation,

$$
              U_j>D_i>U_i>D_k .
$$

This assignment is fixed on the intersection. Otherwise the two assignments would have intersecting relative closures by connectedness and density. At a common limit point we would have $U_j\ge D_i>U_i\ge D_j$ by continuity, contradicting (1) for $j$. Passing to the endpoints of the chord still gives $U_j>D_i=U_i>D_k$: equality with another component would identify distinct points of the embedded surface, since at a crease endpoint the only nonwall faces belong to $U_i,D_i$. This proves (2) for the assigned labels.

To see how the assignments agree between different creases, work on side $ij$ with coordinate increasing from $i$ to $j$. Let $p,q$ be the respective endpoints of $e_i,e_j$ there. The projected wall edges have the following intervals:

$$
\begin{array}{c|ccc}
 &\text{arm at }p&\text{arm at }q&\text{bridge}\\\hline
\text{upper}&U_i:[p,a]&U_j:[c,q]&U_k:[d,b]\\
\text{lower}&D_i:[p,b]&D_j:[d,q]&D_k:[c,a].
\end{array}
$$

The indicated order within each interval follows from the extrema, exactly as in Lemma 7. We must have $p<q$: otherwise between $q$ and $p$ there would be just the complete pair of bridges. All six endpoints are distinct by genericity.

Immediately to the right of $p$ exactly one of $c,d$ is less than $p$, since the pair $U_i,D_i$ is present. Similarly exactly one of $a,b$ exceeds $q$. If $c<p$ and $a>q$, all six would be present on $(d,b)$. Thus $c<p$ forces $b>q$, and also $a<d$ since otherwise all six would be present on $(d,a)$. The only two orders are consequently

$$
       c<p<a<d<q<b,\qquad
       d<p<b<c<q<a .
$$

In the first order $E_i$ has extra graphs $U_j,D_k$ and $E_j$ has $U_k,D_i$. Indeed the four graphs present just to the right of $p$ or just to the left of $q$ also occur at nearby interior points, since each wall interval is a side of its projected polygon. The second order exchanges upper and lower labels. This proves that the assignment $i\mapsto j$ of the extra upper graph is a three-cycle. Take the corresponding cyclic labeling, so that the first order holds on each side $ij$.

Finally the $D_k$ bridge from $c$ to $a$ is a single straight side of the wall. At $p$ it is strictly below $u_i(p)$, and at $a$ it meets the $U_i$ arm. Thus at $c$ the affine extension of $u_i$ lies strictly above this bridge, which there meets the $U_j$ arm. Since $u_i(c)>u_j(c)$ but $u_i(p)<u_j(p)$, extrapolating back to corner $i$ gives $u_i(i)>u_j(i)$. ∎

*Completion of the lower bound.* Fix a cyclic triple $(i,j,k)$. On the side from $i$ to $k$, the difference $u_i-u_j$ is positive at $i$ but negative where $e_i$ meets that side. Hence $u_i(k)<u_j(k)$. At $k$ we also have $u_j(k)<d_j(k)$ by Lemma 6. Thus the affine function $u_i-d_j$ is negative at $k$. It is positive at both endpoints of $e_k$ by (2) for $(k,i,j)$. It follows that it is positive at both $i$ and $j$, hence everywhere on the side $ij$.

But at $p$ on that side we have $u_i(p)<u_j(p)$ by (2), while $u_j(p)<d_j(p)$ because $p<q$. This contradiction proves the lower bound in Theorem 1. ∎

## 5. A nine-face example

**Theorem 9.** There is an acoptic hexangulation of the torus in $\mathbb R^3$ with five convex faces and four nonconvex faces. All face planes are distinct, and any two faces are disjoint or share exactly one edge.

Each row $(a,b,c,d)$ below specifies the half-space $ax+by+cz\le d$. Let $P$ be the intersection of rows $0$ through $5$, let $T$ be the intersection of rows $6$ through $8$, and put $Q=P\cap T$. We keep the part of the boundary of $P$ outside the open tunnel, and the three tunnel walls inside $P$:

$$
M=(\partial P\setminus\operatorname{int}T)\cup(P\cap\partial T).
$$

$$
\begin{array}{c|rrrr}
i&a&b&c&d\\\hline
0&1&2&1&1\\
1&-1&0&1&1\\
2&1&-1&1&1\\
3&-4&-5&-5&5\\
4&0&-1&-1&1\\
5&2&5&-5&5\\\hline
6&4&11&-2&3\\
7&-11&-6&1&3\\
8&6&-11&4&5
\end{array}
$$

The origin satisfies all inequalities strictly. The horizontal parts of the normals in each triple $0,1,2$ and $3,4,5$ positively span the plane. These triples give $z\le1$ and $z\ge-1$, respectively, and then bound $x,y$. All nine planes are distinct.

Label a vertex by the indices of its tight rows. Here are the complete vertex lists:

$$
\begin{array}{c|l}
P&012,\ 015,\ 025,\ 123,\ 135,\ 234,\ 245,\ 345\\
Q&012,\ 017,\ 028,\ 067,\ 068,\ 128,\ 178,\ 345,\ 347,\ 356,\ 367,\ 456,\ 468,\ 478
\end{array}
$$

These small tables can be checked by intersecting all triples of planes with independent normals and retaining exactly the points satisfying all inequalities of the relevant polytope. This is exhaustive since the tight normals at a vertex span three-space. Each row defines a facet, each vertex is simple, and pairs of labels sharing two indices are joined by an edge. The file `example.py` checks the tables using rational arithmetic.

### 5.1 The two annuli

**Lemma 10.** The six facets of $Q$ in the original planes of $P$ form two disjoint closed disks on $\partial P$ and on $\partial Q$. The remaining portions of these two polyhedral spheres, including the rims of the disks, are embedded annuli meeting precisely along their two common boundary curves.

*Proof.* The facets in planes $0,1,2$ form the closed star of the vertex $012=(0,0,1)$ on $\partial Q$. They are three convex polygons glued along the three edges from that vertex, hence form a disk. The same holds for $3,4,5$ about $345=(0,0,-1)$. The two disks are disjoint: a facet from one and a facet from the other have no common vertex, so as faces of a convex polytope they cannot intersect.

Their union is exactly $\partial P\cap Q=\partial P\cap\partial Q$, since a point of $Q$ lies on $\partial P$ precisely when one of the first six rows is tight. On each disk the rim consists of the edges incident with a tunnel wall. Every point off the rim satisfies the three tunnel inequalities strictly, including both apices. Consequently the same disks lie on $\partial P$, with the same two rims. In particular the interiors in either sphere agree: locally away from the rims the two boundaries coincide, and at a rim a wall cuts the old facet or edge transversely, since the tight normals there are independent.

Deleting the two open disks from each sphere leaves an annulus. The first is $\partial P\setminus\operatorname{int}T$, the second is $P\cap\partial T$, and only their rims coincide. ∎

*Proof of Theorem 9.* To see the individual faces of the first annulus, each facet of $P$ contains exactly one of the two apices. Its intersection with $Q$ is a convex polygon containing that apex and meeting the original facet boundary exactly along initial segments of the two incident edges. Indeed the new points on old edges are

$$
017,\quad028,\quad128,\qquad347,\quad356,\quad456.
$$

Each is strictly between an apex and the other endpoint. No other old edge meets $Q$: both old indices would have to be tight together somewhere on $Q$, hence at a vertex in the table.
Thus in each old facet we replace the path through its apex by the complementary rim path in the same plane. Apart from its two endpoints that path is strictly inside the old facet. It leaves a single simple polygon. At each internal vertex of the new path its angle is $2\pi$ minus the angle of the removed convex polygon, hence reflex. The two endpoints have convex angles because the cut is transverse. The remaining old corners are unchanged.

The second annulus consists of the three convex wall facets of $Q$. Reading the two tables gives the following cyclic orders on $M$ (orientation can be reversed in any row).

$$
\begin{array}{c|cccccc|l}
i&&&\text{vertices}&&&&\text{reflex vertices}\\\hline
0&015&017&067&068&028&025&067,\ 068\\
1&015&017&178&128&123&135&178\\
2&025&028&128&123&234&245&-\\
3&123&135&356&367&347&234&367\\
4&234&245&456&468&478&347&468,\ 478\\
5&015&025&245&456&356&135&-\\
6&067&068&468&456&356&367&-\\
7&017&067&367&347&478&178&-\\
8&028&068&468&478&178&128&-
\end{array}
$$

Two old faces still intersect only in their common edge, possibly shortened at one end, or not at all. Two walls meet as facets of $Q$. An old face and a wall meet precisely in the intersection of the corresponding facets of $Q$, which is empty or one rim edge. Here in each simple three-polytope a pair of facets through a common vertex always shares an edge. There are therefore no extra contacts, and the rims have identical edge subdivisions in both annuli.

By Lemma 10, the union is a connected embedded closed surface. At a seam vertex the two intervals in the links of the annuli join to form a single circle. The outward orientations of $\partial P$ and $\partial Q$ agree on the removed disks, so reversing the wall annulus makes the two orientations compatible at both rims. The surface has $18$ vertices, $27$ edges and $9$ faces, hence Euler characteristic zero. It is a torus. Only the faces in planes $0,1,3,4$ are nonconvex, as claimed. This also supplies equality in Theorem 1. ∎

## AI Usage
OpenAI Dot found the example, developed the proof, generated and checked the sign certificates, and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum and L. Szilassi, [Geometric realizations of special toroidal complexes](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf), *Contributions to Discrete Mathematics* **4** (2009), no. 1, 21–39. [DOI:10.55016/ojs/cdm.v4i1.61986](https://doi.org/10.55016/ojs/cdm.v4i1.61986).
2. L. Szilassi, [Locally and globally regular toroids with less than 16 hexagonal faces](https://archive.bridgesmathart.org/2010/bridges2010-511.pdf), *Bridges 2010: Mathematics, Music, Art, Architecture, Culture*, 511–512.
