# Isohedra with Arbitrarily Many Sides per Face

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Grünbaum conjectured that a face of an isohedron has at most 30 sides. We construct a face-transitive polyhedron with strictly star-shaped $(2m+1)$-gonal faces for every positive integer $m$. The faces are individually simple, although the surface may intersect itself. The construction alternates two kinds of sides: one is fixed by a vertical reflection, the other reversed by a half-turn about a horizontal axis.

## The conjecture
We use Grünbaum’s definition [1, PDF pp. 1–2]. A polyhedron is a family of simple planar polygons, no two coplanar. Each edge must belong to exactly two faces. The faces around each vertex must form a single circuit of length at least three, and the face adjacency graph along edges must be connected. An *isohedron* has a symmetry group transitive on its faces. Self-intersections of the surface are allowed.

Grünbaum’s Conjecture 4 [1, PDF p. 7] asserts that the number of sides of a face is at most 30. It does not restrict the symmetry group. We use a dihedral action on horizontal directions, with some elements also reversing height. A related use of dihedral symmetry and half-turns for quadrilateral faces appears in [2, Sec. 7.2].

**Theorem 1.** For each integer $m\ge1$ there is an isohedron with $12m+4$ faces, each a strictly star-shaped polygon with $2m+1$ sides. In particular, $m=15$ gives 184 faces with 31 sides each.

[Figure 1 in the PDF](note.pdf#page=1) shows the projected faces for $m=3$ and $m=15$.

## One face
Put

$$
 n=6m+2,\qquad \delta=\frac{\pi}{n},\qquad
 \theta_j=(j+\tfrac12)\delta,\qquad s=\tan\delta .
$$

The angles $\theta_0,\ldots,\theta_{2m}$ are in $(0,\pi/2)$. For $0\le i<m$ set
$\alpha_i=\theta_{2i+1}$, $t_i=\tan\alpha_i$ and

$$
 P_i(w)=(1-t_iw,\ t_i+w,\ t_iw),\qquad P_i^\pm=P_i(\pm s).
$$

In the plane $x+z=1$ take the closed polygonal path

$$
 O,\ P_0^-,\ P_0^+,\ P_1^-,\ P_1^+,\ \ldots,\ P_{m-1}^-,\ P_{m-1}^+,\ O,
 \qquad O=(0,0,1).
$$

Call $P_i^-P_i^+$ a chord. We call the other sides radial because their horizontal projections lie on rays from the origin.

**Lemma 2.** This path bounds a simple strictly star-shaped polygon $P$ with $2m+1$ sides.

*Proof.* Horizontal projection is an affine isomorphism on our plane. Writing $R_\alpha$ for planar rotation by $\alpha$, the projected chord is parametrized by

$$
 (1-t_iw,\ t_i+w)=\sec\alpha_i\,R_{\alpha_i}(1,w),\qquad -s\le w\le s .
$$

Its polar angle increases strictly from $\theta_{2i}$ to $\theta_{2i+2}$. Thus the open chords occupy disjoint open angular sectors. At the common bounding ray of successive chords the two successive endpoints have different radii: the first has $x<1$ and the next $x>1$. Their connecting radial side points outwards. The first radial side also points outwards, while the last returns to the origin. These observations give a simple path apart from its prescribed closure. No consecutive sides are collinear, including at $O$.

Choose a projected point of small positive radius at an angle strictly between $\theta_{2m-2}$ and $\theta_{2m}$. It is strictly left of every directed radial side. It is also strictly left of every chord, since the origin is. Thus the angle about this point increases strictly along the boundary. Its total increase is a positive multiple of $2\pi$ and, by simplicity, equals $2\pi$. Every ray from the point meets the boundary exactly once. This gives the open-segment condition in [1, PDF p. 2]. ∎

## The face orbit
Let $M_j$ denote reflection in the vertical plane at azimuth $\theta_j$, and let $Z$ reverse the sign of $z$. Then $T_j=M_j Z$ is a half-turn about the horizontal line at angle $\theta_j$. Define

$$
 H=\langle M_0,M_{2m}\rangle,\qquad G=\langle H,T_1\rangle .
$$

The product $M_{2m}M_0$ rotates by $4m\delta$. Since $\gcd(m,n/2)=1$, it generates the rotations by multiples of $4\delta$. Thus $H$ has order $n$: it consists of these rotations and the $M_{2i}$, with subscripts taken modulo $n$. Conjugation by $T_1$ preserves $H$, since it inverts these rotations and sends $M_{2i}$ to $M_{2-2i}$. Hence $G=H\cup HT_1$ has order $2n$ and contains every $T_{2i+1}$.

Take all the faces $gP$, $g\in G$. The plane $x+z=1$ has trivial stabilizer: an element fixing the normal $(1,0,1)$ must preserve height and thus lie in $H$, whose only element fixing the positive $x$ direction is the identity. We obtain $2n$ distinct planes of the form

$$
 x\cos\beta+y\sin\beta+\varepsilon z=1,\qquad \varepsilon\in\{-1,1\}.
$$

In particular all are tangent to the sphere of radius $1/\sqrt2$ centered at the origin.

**Lemma 3.** Each edge belongs to exactly two faces, and all faces are connected by edge adjacencies.

*Proof.* A radial side at $\theta_{2i}$ is fixed pointwise by $M_{2i}$. The chord parametrization gives $T_{2i+1} P_i(w)=P_i(-w)$, so this half-turn exchanges its endpoints. Each side of $P$ is therefore a side of a second face. No third plane can contain the line of that edge: projecting the sphere along the line reduces the assertion to the fact that at most two tangents to a circle pass through a given point. In particular there are no partial overlaps with a third face along the edge. Finally the side pairings include the generators $M_0,M_{2m},T_1$. Translating these adjacencies by $G$ gives connectivity. ∎

**Lemma 4.** The incident faces form a single $n$-cycle at $O$ and a single four-cycle at every $P_i^\pm$.

*Proof.* Exactly the $n$ faces $hP$, $h\in H$, contain $O$: the other planes have $\varepsilon=-1$. At $hP$ the two neighbors around $O$ are $hM_0P$ and $hM_{2m}P$. This is a connected graph of degree two by the definition of $H$.

Now take either endpoint of chord $i$, put $j=2i+1$, and write $k$ for the index of its radial side and $\ell$ for the index at the other endpoint. Thus $\{k,\ell\}=\{j-1,j+1\}$ and $M_kT_j=T_jM_\ell$. The four faces

$$
 P,\qquad M_kP,\qquad M_kT_jP=T_jM_\ell P,\qquad T_jP
$$

are distinct and consecutive around that endpoint, closing back to $P$. Indeed their common edges in this order are the radial side, the reflected chord, the half-turned opposite radial side and the original chord. No further plane passes through the point: $(x,y)\ne(0,0)$, so for each fixed $\varepsilon$ the displayed plane equation admits at most two azimuths $\beta$ modulo $2\pi$. ∎

By symmetry these checks cover every edge and every vertex. The group $G$ is transitive on the faces, proving Theorem 1.

### Intersections of edges
In fact distinct edges meet only at shared endpoints. Lemma 4 already excludes a vertex in the interior of another edge. For edge interiors, index horizontal rays $\theta_j$ modulo $2n$. The generators preserve the parity of $j$. A radial edge therefore projects to an even-indexed ray; an open chord projects strictly between two consecutive even-indexed rays.

Two open chords can meet only if their sectors coincide, with the same middle ray $\beta$. At angle $\theta$ their horizontal radii are $\sec\alpha_i\sec(\theta-\beta)$ for the respective original indices $i$, so equality requires the same $i$. The stabilizer of the original middle ray consists of the identity and $T_{2i+1}$: on horizontal directions $G$ acts faithfully as a dihedral group. Both preserve the same chord.

An image of the radial side at $\theta_{2i}$ has height $z=\varepsilon(1-r\cos\theta_{2i})$ at horizontal radius $r$. Equal indices and equal signs give identical sides if the rays agree. Equal indices and opposite signs cannot give the same ray: modulo 4 the even ray index is unchanged under $H$ and changes by 2 under $HT_1$. For indices $i<j$ an intersection at positive radius would require opposite signs and

$$
 r=\frac{2}{\cos\theta_{2i}+\cos\theta_{2j}}
 \ \ge\ \frac{2}{\cos\theta_{2i}+\cos\theta_{2i+2}}
 =\sec\alpha_i\sec\delta,
$$

which is at least as large as every radius on the $i$-th radial side, with equality possible only at its outer endpoint.

## AI Usage
OpenAI Dot developed the construction and proof and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum, [Can Every Face of a Polyhedron Have Many Sides?](https://faculty.washington.edu/moishe/branko/BG273%20Large%20faces.pdf#page=7), in *Geometry, Games, Graphs and Education: The Joe Malkevitch Festschrift*, COMAP, 2008, pp. 9–26.
2. B. Grünbaum and G. C. Shephard, [Isohedra with dart-shaped faces](https://faculty.washington.edu/moishe/branko/BG240.Dart-shaped%20faces.pdf#page=16), *Discrete Mathematics* 241 (2001), 313–332.
