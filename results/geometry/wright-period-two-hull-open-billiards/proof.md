# Wright's convex-hull conjecture for open billiards is false (2011)

Alexey Kravatskiy\
Research led by OpenAI Dot\
30 December 2026

## Abstract

Three congruent strictly convex analytic ellipsoids in $\mathbb R^D$, for any $D\ge3$, can have a period-three billiard trajectory entirely outside the convex hull of all their period-two collision points. The obstacles satisfy the no-eclipse condition and may be chosen arbitrarily close to spheres. An explicit family places the period-three orbit and the six period-two points in distinct parallel planes. A second construction in $\mathbb R^3$ has a full-dimensional period-two hull. This refutes both assertions of Wright's Conjecture 11.2 (2011), repeated in his doctoral thesis.

## Original question

[Wright (2011/2013), Definition 11.1 and Conjecture 11.2](https://arxiv.org/pdf/1112.6066v1#page=11) considers a finite family $K_1,\ldots,K_u$ of pairwise disjoint, compact, strictly convex obstacles with $C^2$ boundaries in $\mathbb R^D$, where $D\ge2$ and $u\ge3$. The obstacles satisfy the no-eclipse condition: for distinct $i,j,k$, the convex hull of $K_i\cup K_j$ is disjoint from $K_k$. Reflection obeys the Euclidean specular law.

For each pair $i\ne j$, let $p_{ij}\in K_i$ and $p_{ji}\in K_j$ be the points realizing the distance between the two obstacles. The segment joining them is a period-two trajectory. Write
$$
H=\operatorname{conv}\{p_{ij}:1\le i,j\le u,\ i\ne j\}.
$$
Given a periodic orbit with collision points $q_1,\ldots,q_n$ and period $n\ge3$, Wright conjectures:

> “Then each $q_j$ is contained in $H$. Furthermore, the non-wandering set $M_0$ is contained in $H$.”
>
> [Wright, 2011 preprint, Conjecture 11.2, p. 11](https://arxiv.org/pdf/1112.6066v1#page=11); [2013 article, p. 1396](https://doi.org/10.4153/CJM-2013-030-0).

Here containment of the non-wandering set means containment of the position coordinates of its collision states. The conjecture was repeated in [Wright's thesis, Conjecture 3.5.2, p. 26](https://api.research-repository.uwa.edu.au/ws/portalfiles/portal/4598925/Wright_Paul_2014.pdf#page=38), with the hull denoted by $H_2$. The main construction below has $n=u=3$, so the indexing discrepancy in the printed conjecture does not affect the counterexample.

## Three congruent ellipsoids
**Theorem.** For every integer $D\ge3$ and every $\tau\in(0,1)$, there are three congruent analytic ellipsoids in $\mathbb R^D$ satisfying the no-eclipse condition, with all six period-two collision points in the hyperplane of height $\sqrt3\,\tau/2$. A periodic trajectory of primitive period three lies entirely at height $\tau$. Consequently its distance from $H$ is at least $\tau(1-\sqrt3/2)>0$. The ellipsoids converge in $C^\infty$ to three disjoint unit spheres as $\tau\downarrow0$.

**Proof.** Let $E$ be the horizontal coordinate plane and let $e_0,e_1,e_2\in E$ be unit vectors at angles $0,2\pi/3,4\pi/3$. Thus
$$
e_0+e_1+e_2=0,\qquad e_i\cdot e_j=-\tfrac12\quad (i\ne j).
$$
Indices are taken modulo three. Let $h$ be the third coordinate unit vector and $W=(E\oplus\mathbb Rh)^\perp$. Put $c_i=10e_i$. For the closed Euclidean unit ball $B^D$, define $K_i=c_i+T_i(B^D)$, where
$$
T_i(x+t h+w)=x+
 \bigl(-\tau e_i\cdot x+\sqrt{1-\tau^2}\,t\bigr)h+w
$$
for $x\in E$, $t\in\mathbb R$, $w\in W$. Height means the scalar product with $h$. The map $T_i$ is invertible, so each $K_i$ is a compact strictly convex ellipsoid with analytic boundary and positive principal curvatures. Rotation by $2\pi/3$ in $E$, fixing its orthogonal complement, permutes the $K_i$. As $\tau\downarrow0$, the boundary maps $u\mapsto c_i+T_i u$ on the unit sphere converge in $C^\infty$ to the corresponding spherical embeddings.

For any horizontal unit normal $n\in E$, the maximum of $n\cdot(y-c_i)$ over $y\in K_i$ equals the maximum of $n\cdot x$ over $\|x\|^2+t^2+\|w\|^2\le1$. Equality holds only at $x=n$, $t=0$, $w=0$. Hence the unique support point is
$$
P_i(n)=c_i+n-\tau(e_i\cdot n)h.
\tag{1}
$$
Its outward Euclidean unit normal is $n$, since it lies on the supporting plane $n\cdot y=n\cdot c_i+1$ and the boundary is smooth.

### No eclipse.
The orthogonal projection of $K_i$ onto $E$ is the closed unit disk $c_i+B_E$, where $B_E$ denotes the unit disk in $E$. The projected disks are disjoint because the distance between centers is $10\sqrt3>2$. Projection commutes with convex hull, so the projection of $\operatorname{conv}(K_i\cup K_j)$ is the stadium $[c_i,c_j]+B_E$. The third center is at distance $15$ from the segment $[c_i,c_j]$, the altitude of the equilateral triangle of centers. Since $15>2$, this stadium misses the third disk. The three original ellipsoids therefore satisfy the no-eclipse condition.

### The period-two collision points.
For $i\ne j$ put $n_{ij}=(e_j-e_i)/\sqrt3$. The identity $e_i\cdot n_{ij}=e_j\cdot(-n_{ij})=-\sqrt3/2$ and (1) give
$$
\begin{aligned}
p_{ij}&=c_i+n_{ij}+\tfrac{\sqrt3}{2}\tau h,\\
p_{ji}&=c_j-n_{ij}+\tfrac{\sqrt3}{2}\tau h .
\end{aligned}
$$
The displacement is $(10\sqrt3-2)n_{ij}$. For any $a\in K_i$, $b\in K_j$ the supporting planes give
$$
\|b-a\|\ge n_{ij}\cdot(b-a)\ge10\sqrt3-2.
$$
Equality holds at the displayed points, and only there by uniqueness of the support extrema. Thus these are precisely the nearest-pair endpoints. Their outward normals are $n_{ij}$ and $-n_{ij}$, and the segment, which misses all other obstacles by no eclipse, reflects straight back at both ends.

Conversely, any period-two trajectory between convex obstacles has a displacement parallel to the outward normal at its first endpoint and to the negative outward normal at its second. The same supporting-plane inequality shows that it realizes their distance. Thus no other period-two collision points are omitted, and
$$
H\subset\{y:h\cdot y=\tfrac{\sqrt3}{2}\tau\}.
\tag{2}
$$

### The period-three trajectory.
Consider the points
$$
q_i=P_i(-e_i)=9e_i+\tau h,\qquad i=0,1,2.
$$
Their outward unit normals are $-e_i$, and their positions form an equilateral triangle at height $\tau$. The incoming and desired outgoing unit directions at $q_i$ are
$$
v_i^-=\frac{e_i-e_{i-1}}{\sqrt3},\qquad
v_i^+=\frac{e_{i+1}-e_i}{\sqrt3}.
$$
Since $v_i^-\cdot(-e_i)=-\sqrt3/2$, the specular reflection law holds:
$$
v_i^- -2\bigl(v_i^-\cdot(-e_i)\bigr)(-e_i)
=\frac{-2e_i-e_{i-1}}{\sqrt3}
=\frac{e_{i+1}-e_i}{\sqrt3}=v_i^+ .
$$
Each collision is transverse. For $i\ne j$,
$$
(-e_i)\cdot(q_j-q_i)=27/2>0,
$$
so the open segment $(q_i,q_j)$ lies strictly in the exterior of the supporting plane at $q_i$; the analogous assertion at $q_j$ holds as well. Hence that open segment meets neither endpoint obstacle. It misses the third obstacle by no eclipse. Following the segments in cyclic order thus yields a genuine periodic orbit of primitive period three. Each collision state belongs to the non-wandering set. The entire trajectory is at height $\tau$, whereas (2) places $H$ at height $\sqrt3\,\tau/2$. This proves both asserted failures.
$\square$

## A full-dimensional hull in three dimensions
The obstruction persists when the hull $H$ is not contained in a plane. Take $D=3$, $\tau=1/2$ in the preceding construction and add $K_3$, the unit ball centered at $c_3=-100h$.

Every original ellipsoid is contained in the ball of radius $\sqrt{1+\tau}<2$ around its center. Indeed its shape matrix is
$$
A_i=T_iT_i^\top=I-\tau(e_i h^\top+h e_i^\top)
$$
with eigenvalues $1+\tau,1-\tau,1$. All four obstacles have circumradius at most $2$. To verify no eclipse, it suffices that every third center has distance greater than $4$ from the segment joining any other two centers. For the original three centers this distance is $15$; for $c_3$ and any segment between horizontal centers it is at least $100$. For a horizontal center $c_i$ and $[c_j,c_3]$ with $j\ne i$, the distance is at least the distance from $10e_i$ to its horizontal projection $[0,10e_j]$, which is $10$ because $e_i\cdot e_j=-1/2$. This proves no eclipse for the four obstacles. It leaves the original period-three trajectory and the original nearest-pair endpoints unchanged.

Let $a\in K_i$, $b\in K_3$ realize the distance between an original ellipsoid and the new ball. Write $n=(b-a)/\|b-a\|=n_E+n_hh$, where $n_E\in E$. The first variation of squared distance along segments in $K_i$ gives $n\cdot(a'-a)\le0$ for every $a'\in K_i$, so $a$ is the unique support point in direction $n$. We have
$$
|h\cdot a|<2,\quad \|a_E\|\le11,\quad h\cdot b\le-99,\quad \|b_E\|\le1.
$$
It follows that $n_h<0$, and, if $n_E\ne0$, then $-n_h/\|n_E\|>97/12$. The support formula for the ellipsoid gives
$$
a=c_i+\frac{A_i n}{\sqrt{n^\top A_i n}},
$$
by maximizing $n\cdot T_i u$ over $\|u\|\le1$. Its height is therefore
$$
h\cdot a=\frac{n_h-\tau e_i\cdot n_E}{\sqrt{n^\top A_i n}}<0,
$$
using $\tau=1/2$. The inequality is also immediate when $n_E=0$. The point $b$ has negative height as well.

Every new period-two endpoint is consequently below height zero. The six old endpoints all have height $\sqrt3/4$ and span a nondegenerate horizontal polygon: $p_{01}$ and its two cyclic rotations have nonzero horizontal projection and are noncollinear. At least one new endpoint lies off their plane. Thus the hull of all period-two points has nonempty interior in $\mathbb R^3$, with maximum height $\sqrt3/4$, while the original period-three trajectory is at height $1/2$. The full-dimensional condition does not restore the asserted containment.

## Related Work

In the same section, [Wright (2013), Section 11.1, p. 1396](https://doi.org/10.4153/CJM-2013-030-0) proves the spherical-obstacle case. He indicates that analogous arguments apply to two-dimensional billiards and hyperspherical obstacles; the explicit proof printed there is the spherical case. The [thesis, Section 3.5](https://api.research-repository.uwa.edu.au/ws/portalfiles/portal/4598925/Wright_Paul_2014.pdf#page=38), submitted in July 2014 for the degree awarded in 2015, again discusses the spherical case and leaves the general higher-dimensional question open. Our example is not a counterexample to the spherical or planar cases. The perturbation of each individual sphere in the construction changes the normal at prescribed positions; it is not an assumption that a nonorthogonal transformation preserves the Euclidean reflection law.

Wright's [thesis summary (2015)](https://doi.org/10.1017/S0004972715000817) and [subsequent study of smooth dependence of Hausdorff dimension for planar open billiards (2016; preprint 2014)](https://arxiv.org/abs/1401.1002v3) address dimension and differentiability. Later studies of marked length spectra by [Bálint, De Simoi, Kaloshin and Leguil (2020; preprint 2018)](https://arxiv.org/abs/1809.08947v3), and [De Simoi, Kaloshin and Leguil (2023; preprint 2019)](https://arxiv.org/abs/1905.00890v4), recover geometric information from periodic trajectories in planar open dispersing billiards under their respective hypotheses. These are different from containment in the convex hull of the nearest-pair endpoints. The present construction disproves that containment in higher dimensions and does not address the other dimension estimates or spectral inverse problems.

## AI Usage

OpenAI Dot led the research, including the geometric construction, proof, literature search and preparation of this note.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the original question, the complete geometric proof (including the full-dimensional variant), and the scope of the related literature. This is not human peer review or formal verification.

## References

- Paul Wright. [Estimates of Hausdorff dimension for non-wandering sets of higher dimensional open billiards](https://doi.org/10.4153/CJM-2013-030-0). *Canadian Journal of Mathematics* 65(6), 1384–1400, 2013. [arXiv:1112.6066v1](https://arxiv.org/abs/1112.6066v1), 2011.
- Paul Wright. [Dimensional characteristics of the non-wandering sets of open billiards](https://api.research-repository.uwa.edu.au/ws/portalfiles/portal/4598925/Wright_Paul_2014.pdf#page=38). Doctoral thesis, University of Western Australia, submitted July 2014.
- Paul Wright. [Dimensional characteristics of the nonwandering sets of open billiards](https://doi.org/10.1017/S0004972715000817). *Bulletin of the Australian Mathematical Society* 92, 511–513, 2015.
- Paul Wright. [Differentiability of Hausdorff dimension of the non-wandering set in a planar open billiard](https://doi.org/10.3934/dcds.2016.36.3993). *Discrete and Continuous Dynamical Systems* 36(7), 3993–4014, 2016. [arXiv:1401.1002v3](https://arxiv.org/abs/1401.1002v3).
- Péter Bálint, Jacopo De Simoi, Vadim Kaloshin and Martin Leguil. [Marked Length Spectrum, Homoclinic Orbits and the Geometry of Open Dispersing Billiards](https://doi.org/10.1007/s00220-019-03448-x). *Communications in Mathematical Physics* 374, 1531–1575, 2020. [arXiv:1809.08947v3](https://arxiv.org/abs/1809.08947v3).
- Jacopo De Simoi, Vadim Kaloshin and Martin Leguil. [Marked Length Spectral determination of analytic chaotic billiards with axial symmetries](https://doi.org/10.1007/s00222-023-01191-8). *Inventiones mathematicae* 233, 829–901, 2023. [arXiv:1905.00890v4](https://arxiv.org/abs/1905.00890v4).
