# The octagon question

Deleting two antipodal vertex pairs from a regular dodecagon gives three octagons, according as the deleted diameters meet at $30^\circ,60^\circ$, or $90^\circ$. Lassak proved that every centrally symmetric planar convex body contains an inscribed affine copy of the second kind. He asked whether the same statement holds on exchanging *“the word ‘second’ into ‘first’ and into ‘third’”* (Lassak 2003, 49). Both answers are yes. The regular-octagon case is due to Grünbaum (Grünbaum 1959). Makeev and Netsvetaev discuss the octagon formed from a regular decagon (Makeev and Netsvetaev 2016). Signed-area arguments also occur in the distinct problem of inscribing similar copies of cyclic quadrilaterals (Akopyan and Avvakumov 2018).

A convex body is compact with nonempty interior. An inscribed polygon has all its vertices on the boundary; its vertices are its extreme points.



**Theorem 1**. *A centrally symmetric polygon has an affine copy inscribed in every centrally symmetric planar convex body if and only if it has at most eight vertices, all on one ellipse. The copy may have the same center as the body.*





*Proof.* Testing the disk forces the vertices to lie on an ellipse. Testing the square gives at most eight vertices, since each side contains at most two extreme points of a polygon. An ellipse through a spanning centrally symmetric set shares its center: subtract its quadratic equation at opposite vertices to see that its linear part vanishes in coordinates about the symmetry center. An affine change of coordinates makes this ellipse a circle. Add antipodal pairs if necessary; it suffices to inscribe an arbitrary centrally symmetric cyclic octagon.

#### Choose the fourth pair.

The four diameters have four positive angular gaps modulo $\pi$. In each pair of opposite gaps, mark the smaller one, choosing either in a tie. The two marked gaps meet at a diameter. Label unit representatives $X,Z,Y,W$ in order, with $W$ on this distinguished diameter. Their angles are $0,\beta,\theta,\delta$, where $0<\beta<\theta<\delta<\pi$. Write $$Z=aX+bY,\qquad W=-cX+dY.$$ All coefficients are positive and $|a-b|<1<a+b$, since $X,Y,Z$ are unit and $X,Y$ are independent. The gaps $g_0=\beta,\ g_1=\theta-\beta,\ g_2=\delta-\theta,\ g_3=\pi-\delta$ satisfy $g_2\le g_0,\ g_3\le g_1$. Consequently $$-c+d(1-a)/b<0,\qquad d-c(1-b)/a>0. \tag{1}$$ Indeed the functional taking value $1$ at $X,Z$ has normal direction $\beta/2$ and takes value $-c+d(1-a)/b$ at $W$. The corresponding functional for $Z,Y$ has normal direction $(\beta+\theta)/2$ and takes value $d-c(1-b)/a$ at $W$. The required signs mean $\pi/2+\beta/2<\delta<\pi/2+(\beta+\theta)/2$, equivalently $g_3<g_1+g_2,\ g_2<g_0+g_3$.

#### Move three pairs.

First suppose $K=-K$ has a smooth boundary $C$ of positive curvature. Use its gauge as a norm. For $x\in C$, move $y$ counterclockwise from $x$ to $-x$. The norm of $z=ax+by$ starts above one and ends below one. At any crossing of $C$, the radial angles of $x,z,y$ occur in this order within a half turn. The same holds for the positive tangents, by positive curvature and central symmetry. The outward normal at $z$ thus pairs negatively with the positive tangent at $y$ and positively with that at $x$. Every crossing is strictly downward: exactly one $y$ works. The implicit function theorem and the two signs show that as $x$ goes around $C$, $y$ advances smoothly with positive speed. By their radial ordering both $y$ and $z$ have degree one on $C$.

Set $w=-cx+dy$, whose radial angle lies between those of $y$ and $-x$. This angle increases strictly. Let $N_x,N_y$ be supporting functionals normalized to equal $1$ at their base points. From $z\in K$ we get $N_x(y)\le(1-a)/b,\ N_y(x)\le(1-b)/a$. Hence $N_x(w)<0<N_y(w)$ by (1). For a positive tangent $x'$, $\det(w,x')$ has the sign of $N_x(w)$, and likewise at $y$. Thus $\det(w,w')=-c\det(w,x')+d\det(w,y')>0$. Since the angle has degree one, $w$ traces a simple radial graph.

#### Match the areas.

Put $J(v)=\oint\det(v,dv)$ and $J_0=2\,\mathrm{area}(K)$. All of $J(x),J(y),J(z)$ equal $J_0$. On expanding $J(z)$, the cross term $S=\oint[\det(x,dy)+\det(y,dx)]$ satisfies $abS=(1-a^2-b^2)J_0$. Therefore $$\frac{J(w)}{J_0}=c^2+d^2-cd\,\frac{1-a^2-b^2}{ab}=1.$$ The last equality follows by expanding the Euclidean squared lengths of the original unit vectors $Z,W$. The radial graph of $w$ and $C$ enclose the same area, so cannot be disjoint: otherwise one radius would be strictly larger in every direction. At an intersection the invertible linear map $X\mapsto x,\ Y\mapsto y$ also sends $Z,W$ to $z,w\in C$. Their negatives complete the octagon.

#### Remove smoothness.

Approximate $K$ in Hausdorff distance by centrally symmetric smooth bodies of positive curvature, for instance by smoothing the support function by circular convolution and adding a small Euclidean disk. Their boundaries converge radially since $K$ contains a disk around $0$. Take convergent subsequences of the four image vertices. Their limits on $\partial K$ obey the same linear relations. Collinear $x,y$ would force $y=\pm x$, inconsistent with $\|ax+by\|=1$ and $|a-b|<1<a+b$. Thus the limiting copy is nondegenerate. ◻



Lassak’s next question on the same page concerns the locations of two additional vertex pairs relative to a single inscribed hexagon; it does not follow from the octagon theorem.

# AI Usage

OpenAI Dot developed the moving-triple construction, the gap labeling, and the signed-area argument, checked the relation to the original question, and drafted the note.

# AI Reviewers

A separate OpenAI Dot run checked Lassak’s original question, the crossing signs and labeling, monotonicity of the fourth polar angle, the signed-area computation, and nondegeneracy in the approximation argument. No human or Lean verification is claimed.





Akopyan, Arseniy, and Sergey Avvakumov. 2018. “Any Cyclic Quadrilateral Can Be Inscribed in Any Closed Convex Smooth Curve.” *Forum of Mathematics, Sigma* 6: e7.





Grünbaum, Branko. 1959. “Affine-Regular Polygons Inscribed in Plane Convex Sets.” *Riveon Lematematika* 13: 20–24.





Lassak, Marek. 2003. “Affine-Regular Hexagons of Extreme Areas Inscribed in a Centrally Symmetric Convex Body.” *Advances in Geometry* 3: 45–51. <https://doi.org/10.1515/advg.2003.004>.





Makeev, V. V., and N. Yu. Netsvetaev. 2016. “Inscribed and Circumscribed Polyhedra for a Centrally Symmetric Convex Body.” *Journal of Mathematical Sciences* 212: 552–57.




