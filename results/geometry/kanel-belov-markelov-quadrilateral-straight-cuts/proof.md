# The problems

In the 1998 correspondence competition of the Tournament of the Towns, Kanel–Belov and Markelov ask in Problem 12(a) whether a quadrilateral admitting a partition into two congruent pieces admits one by a single straight cut (Belov and Markelov 1998, 148). They do not assume convexity. Problem 11 asks whether the pictured square with an attached right isosceles triangle, joined along a leg of the triangle with collinear lower edges, admits any congruent bipartition. The authors’ general convention permits pieces to meet only at points on both of their boundaries. We first use the geometric interpretation (closed pieces), then distinguish the literal arbitrary-set convention.



**Theorem 1**. *Let $P$ be the closed region bounded by a simple quadrilateral with four genuine corners. If $P=A\cup gA$ for a planar isometry $g$ and $A\cap gA$ is nowhere dense, there is a straight line that cuts $P$ into two congruent closed pieces. In particular this holds for congruent closed pieces meeting only on their boundaries.*



# Orbit parity

Write $b=1_P$ and $f=1_A$. Away from the countably many iterates of the closure of $A\cap gA$, we have $$b(g^jx)=f(g^jx)+f(g^{j-1}x)\qquad(j\in\mathbb Z).$$ The allowed $x$ form a dense set by the Baire theorem. The sum of the $b$-values around a finite orbit is even. For an infinite orbit the same holds over any finite block with exterior guards: sum from $j=l$ to $r-1$ with $g^{l-1}x,g^r x\notin P$ and use the identity at $r$ to see that $f(g^{r-1}x)=0$.

Consider a supporting line of a side, or a supporting ray when working with sides on lines through a rotation center. Suppose that distinct powers of $g$ send the support to distinct supports (with powers taken modulo the order if finite). Transfer the side intervals on the members of that orbit to one reference support. They cover its points with even multiplicity, except at endpoints. Indeed, take a generic relative-interior point of a transferred interval and omit transformed side endpoints, radial tangency feet and intersections with noncoincident supporting sets. These exceptions are countable. Crossing its supporting line near that point switches precisely the boundary indicators associated to the intervals containing it. In a finite orbit compare their even sums. For an unbounded translation or glide, choose two exterior guards enclosing every relevant position. For an irrational rotation the concentric circle of the test point has an open arc outside $P$: it crosses at least one of the tested sides transversely. Both halves of the rotation orbit are dense on that circle, so the guards can again be chosen to enclose all relevant positions. They stay exterior in a neighborhood, where we compare the sums on the two sides. This proves even coverage. In particular no side interval can be alone in its orbit; a pair of intervals must coincide after transfer; and every interior interval endpoint has even total multiplicity.

# Classifying the motion

A nonidentity involution makes $P$ invariant. A half-turn gives a parallelogram and a center cut. A reflection fixes opposite vertices or swaps adjacent pairs, and its axis cuts the quadrilateral into reflected halves. The identity is impossible when the common part is nowhere dense.

#### Translations and glides.

Take coordinates so the motion is horizontal, with a genuine glide of the form $g(x,y)=(x+a,-y)$, $a>0$. Nonhorizontal supports have trivial stabilizers. With four nonhorizontal sides, parity gives either two pairs of equal-length sides or four sides in one orbit. Two pairs give a parallelogram if opposite, and an axis-symmetric kite if adjacent, including the concave kite. In one orbit the slopes can only be $m$ and $-m$; they must alternate, giving a parallelogram. With two nonhorizontal sides the horizontal sides are opposite and the two legs are equal, giving a parallelogram or an isosceles trapezoid.

Three nonhorizontal sides would have to be in one orbit, impossible for a translation because then adjacent sides are parallel. A glide is impossible with just one horizontal side. On generic points the locally finite alternating sum $\sum_{j\in\mathbb Z}(-1)^j b(x+ja,(-1)^j y)$ vanishes. It extends away from the orbit boundaries by local constancy and so vanishes almost everywhere. Integrating over $0<x<2a$ shows that the horizontal section length at $y$ equals that at $-y$ at ordinary heights. A lone horizontal side creates a jump of magnitude its length: the other edge intersections move continuously at that height. A jump off the axis requires a second jump at the reflected height, and a jump on the axis contradicts evenness. There cannot be fewer than two nonhorizontal sides.

#### Rotations: no radial side.

Call a side radial if its supporting line contains the rotation center $O$. A nonradial line has trivial stabilizer because its nonzero foot from $O$ must move; radial sides can be split into intervals on oriented rays, which also have trivial stabilizer. There are at most two radial sides, since adjacent radial lines meet at $O$ and three radial sides would repeat that vertex.

With no radial sides, two line orbits give two length-pairs and hence symmetry. Otherwise all four lines have the same distance $d>0$ from $O=0$. Write the consecutive supports as $n_j\cdot x=d$ with unit normals toward their feet, and $J$ for a quarter-turn. If $\delta_j\in(-\pi,\pi)$ is the signed smaller rotation from $n_{j-1}$ to $n_j$, the preceding and following line coordinates $(Jn)\cdot x$ at their vertex are $s_j$ and $-s_j$, with $s_j=d\tan(\delta_j/2)\ne 0$. Thus the endpoint parity forces the magnitudes $|\delta_j|$ to occur in pairs.

Their signed sum is a multiple of $2\pi$. When all magnitudes coincide, mixed signs force adjacent opposite turns and a repeated supporting line, while equal signs give a square. Otherwise write the two magnitudes as $u,v\in(0,\pi)$. If precisely one pair cancels, the absolute sum is strictly between $0$ and $2\pi$, as it also is if the two pairs have opposite signs but each is internally constant. If all signs agree, then $u+v=\pi$; order $u,v,u,v$ gives antipodal opposite normals, and order $u,u,v,v$ gives normals at $0,u,2u,\pi+u$ after choosing orientation and origin of angles. In the latter case reflection about angle $u$ preserves the quadrilateral.

If both pairs cancel, opposite equal turns cannot be adjacent, so the turns are $a,b,-a,-b$. The vertex angles around $O$ are $a/2,a+b/2,a/2+b,b/2$, and each opposite pair has equal radial distance, respectively $d\sec(a/2)$ and $d\sec(b/2)$. Reflection across angle $(a+b)/2$ would exchange opposite vertices and preserve all boundary edges. It cannot preserve the cyclic orientation of a simple polygon, as this permutation does. This excludes the last case.

#### Rotations: one radial side.

Ray parity forces the side to cross $O$ with equal arms, giving antipodal endpoints $p,-p$. The other three sides are in one line orbit. As in the preceding case transfer the signed foot coordinates. At their two internal vertices the coordinates are $\pm s,\pm t$, with $s,t>0$; at the two remaining endpoints the coordinates have one common magnitude. Endpoint parity first forces $s=t$ (four odd positions could not be canceled by two endpoints), then forces the remaining *signed* coordinates to coincide. Since $p=dn+t_0Jn$ determines the normal from $p,d,t_0$, the outer two normals are antipodal. The intervening side has opposite foot coordinates at its endpoints. Reflection about its normal through $O$ swaps those endpoints and their other tangents to the circle of radius $d$, which have antipodal normals. Hence the intervening side is perpendicular to the outer sides. After a similarity the three lines are $y=\pm1$ and $x=1$; the radial endpoints are $(c,1),(-c,-1)$. Simplicity forces $|c|<1$, or the radial side meets the opposite side. The quadrilateral is half of $[-1,1]^2$ cut by a line through its center. The perpendicular line gives two congruent quarters.

#### Rotations: two radial sides.

The nonradial sides must pair, hence have the same length and the same multiset of endpoint radii. If neither radial edge crosses $O$ in its interior, the two ray intervals also pair, giving a parallelogram or kite. Both cannot cross $O$ by simplicity. If one crosses, its ray intervals are $[0,A],[0,B]$ and must be in the same orbit by parity near zero. The remaining radial side lies on a single ray away from $O$; otherwise a third radial side would meet it at $O$. Its interval must give the symmetric difference, with endpoints $A,B$, where $A\ne B$. The two nonradial sides must each join different radii, since they have the same endpoint-radius multiset. The four vertices in order can be written $$(A,0),\quad(-B,0),\quad Ae,\quad Be ,$$ where $e$ is a nonhorizontal unit vector. Equality of the nonradial side lengths gives $4ABe_x=0$. Thus $e$ is vertical, and its line cuts the quadrilateral into right triangles with legs $A,B$. This concludes the proof of Theorem <a href="#thm:main" data-reference-type="ref" data-reference="thm:main">1</a>.

# The square with an attached triangle

Problem 11’s figure has vertices $v_0=(0,0),v_1=(2,0),v_2=(1,1),v_3=(0,1)$, up to similarity. It is not among the geometric possibilities just found: it is convex and asymmetric, and its parallel sides have lengths summing to $3$, not to its height $1$ as in the half-square case. We can rule it out under the literal convention as well.

Suppose that an open neighborhood $U$ is tested along a finite orbit block with exterior guards and every relevant iterate of $U$ is either interior to $P$ or exterior. At the first occupied position its entire image of $U$ lies in $A$, since its predecessor is exterior. Its successor then lies in the interior of $gA$ and cannot contain any point of $A$ by the boundary condition. This alternation continues, so every occupied run has even length. For translations and glides the exterior guards always exist, making the side-pairing and glide arguments above valid without the Baire hypothesis. Involutions would give symmetry.

For any other rotation, the center $O$ cannot lie outside $P$: the unique nearest point would have both its predecessor and successor outside $P$, so could be covered by neither piece. At maximum distance from $O$ only vertices occur, by strict convexity of squared distance. Each must have a neighbor in that set along the rotation orbit. Four farthest vertices are impossible (the four are not concyclic). With two farthest vertices, they form a guarded path of length two, so their two tangent cones must agree after rotating the first to the second; otherwise a nearby generic displacement gives an odd occupied run. The only equal angles are the right angles at $v_0,v_3$. The clockwise quarter-turn matching their wedges has center $(1/2,1/2)$, where $v_1$ is farther.

For three farthest vertices, the four candidate circumcenters, omitting $v_0,v_1,v_2,v_3$ respectively, are $(1/2,-1/2),(1/2,1/2),(1,1/2),(1,0)$. Of these, the first is exterior, the second leaves $v_1$ farther, and the fourth leaves $v_3$ farther. The remaining triple $v_0,v_1,v_3$ is not equilateral and hence cannot be a closed three-cycle. It must form a guarded path of three. Pull back the tangent cones to the first point and compare generic small displacements. The only allowed occupancy patterns are $000,110,011$; the middle angle must be the sum of the other two. The angles $90^\circ,45^\circ,90^\circ$ make this impossible.

# What changes for nonclosed pieces

If arbitrary nonclosed pieces may overlap on boundaries with interior, Problem 12(a) changes answer. In equilateral coordinates, with squared norm $x^2+xy+y^2$, start from the triangle with vertices $X=(0,1),Y=(0,0),Z=(1,0)$. Notch out $YZD$ with $D=(1/3,1/6)$, leaving the closed quadrilateral $XYDZ$. The notch includes the open base $YZ$ but not the two slanted edges. The three rotated notches under the centroid’s $120^\circ$ rotation $g$ occupy distinct centroid-to-side triangles. Every orbit in the original triangle therefore has two occupied points in the quadrilateral or lies in the common invariant core $K$ (the centroid itself is fixed). On a two-point orbit intersection put the unique $x$ with $x,gx$ both present in $A$. On $K$ put $K\setminus S$ in $A$, where $S$ is countable dense with at most one point of each orbit and avoiding the centroid. Such an $S$ is chosen from a countable base: $K$ is star-shaped with respect to the centroid and has no isolated points, since the centroid lies strictly outside both slanted edges of every notch. The shared points of $A,gA$ all lie in $K$ and in both boundaries because $S,gS$ are dense in $K$. Their union is the notched quadrilateral.

There is no straight congruent cut. It must meet the unique reflex corner $D$. If both rays of the line enter the interior at $D$, the side containing $Y,Z$ has two regions meeting only at $D$, whereas the other side is convex. Otherwise the interior ray reaches $X$ or an interior point of $XY$ or $XZ$. The cut to $X$ gives triangles sharing $DX$ and unit sides, but $YD^2=7/36\ne13/36=ZD^2$. A cut to another point gives a triangle and quadrilateral unless the latter’s corner at $D$ is flat. This forces the endpoint to be $(0,1/4)$ or $(2/3,1/3)$ respectively; the triangle retaining $X$ then has a unit side, and every side of the other triangle is shorter. Thus the closed-piece question and the unrestricted reading have opposite answers.

# Related work

Eriksson and, for the orientation-reversing case, El-Khechen, Fevens, Iacono, and Rote study algorithms for two-piece polygonal cuts (Eriksson 1996; El-Khechen et al. 2008). Sadovnichii and Markelov study the different center-on-seam question from the same problem set (Sadovnichii and Markelov 2025). Problem 12(b), asking whether a bisectable quadrilateral must have a symmetry, already has a negative answer: a nonsymmetric right trapezoid arises by joining two adjacent congruent quarters of a square (Tournament of the Towns 2009). It is not a new result here.

# AI Usage

OpenAI Dot developed the orbit-parity argument, the geometric motion classification, the angle obstruction for Problem 11, and the separate Borel example. The proofs use no computer search or formal verification.

# AI Reviewers

An independent OpenAI reviewer checked the exact problem and shared-boundary convention, the supporting-line and ray cases, the exterior-guarded tangent-cone obstruction, and the dense orbit selection in the arbitrary-set example.





Belov, A. Ya., and S. V. Markelov. 1998. “Partitions into Congruent Parts.” *Mathematical Education*, no. 3–4 (6–7). <https://www.mathnet.ru/eng/mo301>.





El-Khechen, Dania, Thomas Fevens, John Iacono, and Günter Rote. 2008. “Partitioning a Polygon into Two Mirror Congruent Pieces.” Proceedings of the 20th Canadian Conference on Computational Geometry, pp. 131–134. <https://page.mi.fu-berlin.de/rote/Papers/pdf/Partitioning%2Ba%2Bpolygon%2Binto%2Btwo%2Bmirror%2Bcongruent%2Bpieces-full.pdf>.





Eriksson, Kimmo. 1996. “Splitting a Polygon into Two Congruent Pieces.” *American Mathematical Monthly* 103 (5): 393–400.





Sadovnichii, A. Yu., and Yu. S. Markelov. 2025. “Problem of Cutting a Polygon into Two Congruent Parts.” *Matematicheskoe Prosveshchenie*, 3rd series, 35: 217–28. <https://www.mathnet.ru/eng/mp1170>.





Tournament of the Towns. 2009. “Dividing Polygons.” <https://problems.ru/view_problem_details_new.php?id=67645>.




