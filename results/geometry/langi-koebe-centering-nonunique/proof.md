#### The question.

Lángi’s Theorem 3 establishes Möbius centering for several notions of the center of a Koebe polyhedron. In [the September 2018 revision, Problem 2](https://arxiv.org/pdf/1804.07572v2#page=19) (journal p. 219), he asks (Lángi 2021):

> Prove or disprove that the Möbius transformations in Theorem 3 are unique up to Euclidean isometries. *[Lángi, Problem 2, September 2018](https://arxiv.org/pdf/1804.07572v2#page=19)*

We give a negative answer for the equal-weight vertex centroid, denoted $\mathrm{cm}_0$ in that theorem. The separate volume-centroid existence question is not addressed.

#### The bipyramid.

Let $P$ be the convex hull of the three equator vertices $$(2\cos(2\pi j/3),2\sin(2\pi j/3),0),\qquad j=0,1,2,$$ and the apices $(0,0,\pm H)$, where $H=2/\sqrt3$. The three equator edges touch the unit sphere at their midpoints. Each lateral edge joins perpendicular radius vectors of lengths $2$ and $H$, so its line has distance $2H/\sqrt{4+H^2}=1$ from the origin. The foot lies strictly inside the segment, as follows by minimizing the squared norm along it. Thus $P$ is a Koebe polyhedron. Its vertex centroid is the origin.

#### A second centering.

For $0\le t<1/H$ define $$F_t(x,y,z)=\frac{(\sqrt{1-t^2}\,x,\sqrt{1-t^2}\,y,z-t)}{1-tz}.$$ This invertible projective map has positive denominator throughout $P$. It preserves the face lattice and carries each segment to the segment joining the images of its endpoints, since it reweights convex combinations by the positive denominators. The identity $$1-|F_t(x,y,z)|^2
  =\frac{(1-t^2)(1-x^2-y^2-z^2)}{(1-tz)^2}$$ shows that it preserves the sphere and therefore the tangency of all the edges, with contact points still on the segments. In stereographic coordinate $(x+iy)/(1-z)$ its restriction to the unit sphere acts by multiplication by $\sqrt{(1-t)/(1+t)}$, so it is Möbius. It realizes the action in (Lángi 2021): face planes map projectively, and the vertex circles, obtained by intersecting the sphere with the polar planes of vertices, are transported because the homogeneous sphere form is preserved up to scale.

The three equator vertices of $F_t(P)$ have height $-t$; their horizontal coordinates sum to zero. The sum of the five heights is $$-3t+\frac{H-t}{1-Ht}+\frac{-H-t}{1+Ht}
 =t\left(\frac{2(H^2-1)}{1-H^2t^2}-3\right).$$ It vanishes at $t=0$ and at $t=\sqrt{7/12}<1/H$. At the latter parameter the upper apex has height $\sqrt3(5+\sqrt7)/4>2$, although all vertices of $P$ have norm at most $2$. An isometry between the two polyhedra would preserve their common vertex centroid, hence these norms. There is no such isometry.

# Related Work

The starting symmetric bipyramid is a standard Koebe realization; see (Belotti, Joswig, and Panizzut 2022, Eq. (9)). Springborn’s uniqueness theorem (Springborn 2005) concerns the centroid of the tangency points, not of the vertices.

# AI Usage

OpenAI Dot derived the axial projective map and solved the exact centroid equation for the symmetric five-vertex example.

# AI Reviewers

A separate OpenAI geometry agent independently checked the original question’s scope, midscription, admissibility of the projective map, the centroid equation and noncongruence.





Belotti, Mara, Michael Joswig, and Marta Panizzut. 2022. “Algebraic Degrees of 3-Dimensional Polytopes.” *Vietnam Journal of Mathematics* 50: 581–97. <https://doi.org/10.1007/s10013-022-00559-2>.





Lángi, Zsolt. 2021. “Centering Koebe Polyhedra via Möbius Transformations.” *Groups, Geometry, and Dynamics* 15: 197–221. <https://doi.org/10.4171/GGD/596>.





Springborn, Boris A. 2005. “A Unique Representation of Polyhedral Types: Centering via Möbius Transformations.” *Mathematische Zeitschrift* 249: 513–17. <https://arxiv.org/abs/math/0401005>.




