# The question

Zamfirescu asked when two points at maximal intrinsic distance in a compact, centrally symmetric subset $C$ of a Hilbert space must be negatives of each other. In particular:

> In particular, what happens if $C$ is a surface homeomorphic to the sphere or even convex? *Zamfirescu, Problem 16, p. 222 (2009) (Zamfirescu 2009)*

Here the intrinsic distance is the infimum of Euclidean lengths of rectifiable paths contained in the set. We answer the spherical question. The example is not convex.



**Theorem 1**. *There is a compact centrally symmetric embedded topological two-sphere in $\mathbb R^4$ whose intrinsic diameter is $2\sqrt2$ and is realized by a pair of orthogonal unit vectors. Its two opposite poles also realize that diameter.*



# Construction and intrinsic distances

Let $t\in\mathbb R/2\pi\mathbb Z$, set $\phi(t)=(\pi/3)\sin(5t)$, and draw the following latitude curve on the unit sphere in $\mathbb R^3$: $$\Gamma(t)=
 (\cos t\cos\phi(t),\ \sin t\cos\phi(t),\ \sin\phi(t)).$$ Since $\cos\phi\ge 1/2$, the curve is regular and its longitude determines $t$. It is therefore simple. Also $\Gamma(t+\pi)=-\Gamma(t)$. Define $$X=\bigl\{((1-|z|)\Gamma(t),z): -1\le z\le1,\ 
                      t\in\mathbb R/2\pi\mathbb Z\bigr\}.$$ Each latitude except the two poles is a copy of the curve. The parametrization is a continuous bijection from the suspension of a circle to $X$, so it is a homeomorphism. Negation acts by $(t,z)\mapsto(t+\pi,-z)$.

Write $R=\sqrt2$ and $d$ for the intrinsic distance on $X$. The meridian at fixed $t$ has length $u=R(1-z)$ to the north pole and $2R-u$ to the south pole. Consequently $$d(p_1,p_2)\le\min\{u_1+u_2,\ 4R-u_1-u_2\}\le 2R .$$ This path metric induces the topology of $X$. It majorizes ambient distance, and nearby points have paths of small length by using one meridian and then a short latitude arc. At the poles the meridian alone suffices. The two poles are at distance $2R$: any path between them meets the equator and each equatorial point is at ambient distance $R$ from each pole.

Consider the equatorial points $x=(\Gamma(0),0)$ and $y=(\Gamma(\pi/2),0)$. They are orthogonal unit vectors. Their forward link arc has length at least $$\int_0^{\pi/2}|\phi'(t)|\,dt
   =\frac{\pi}{3}\int_0^{5\pi/2}|\cos w|\,dw
   =\frac{5\pi}{3}>\pi R ,$$ because $|\Gamma'|^2=\cos^2\phi+(\phi')^2$. The complementary arc contains the antipodal image of the forward arc, so its length also exceeds $\pi R$.

The map $(w,z)\mapsto(w,|z|)$ is 1-Lipschitz in the ambient space, fixes $x,y$, and folds $X$ onto its upper cone. It is therefore enough to check paths in that cone. A path through its pole has length at least $2R$. Away from the pole, use radial coordinate $r=R(1-z)$ and link arclength $\ell$. The cone parametrization and length element are $$(w,z)=((r/R)\Gamma(t),1-r/R),\qquad
 ds^2=dr^2+r^2\,d(\ell/R)^2.$$ Indeed $\Gamma$ is a unit vector orthogonal to its derivative. For a path missing the pole, lift the angle $\theta=\ell/R$ continuously to the real line with initial value zero. The planar development $r(\cos\theta,\sin\theta)$ preserves the length of every subarc, by the length element above. This applies to every rectifiable path: its compact image avoids $r=0$, so the formula holds in regular charts after arclength parametrization.

Both arc estimates show that the absolute value of any lifted terminal angle is greater than $\pi$. At the first time that $\theta=\pi$ or $-\pi$, denote the radius by $r_*$. The developed path has traveled at least $R+r_*$ by then, the length of its endpoint chord. The remaining length is at least $R-r_*$, the difference in radii. Thus every path from $x$ to $y$ has length at least $2R$. This proves $d(x,y)=2R$.

# Related work and scope

Zamfirescu proved that every intrinsic diameter is opposite when the two-sphere has a nonbifurcating metric (Zamfirescu 2008, Theorem 3 and Corollaries 3–4), extending Vîlcu’s convex-surface result (Vı̂lcu 2000, Proposition 6). The cone apices in our example permit branching: the two strict arc inequalities persist when $y$ varies slightly along the equator, and the shortest paths through the north pole share their incoming segment but have distinct outgoing segments. If $C$ itself is convex in a Hilbert space, then its intrinsic distance equals ambient distance, and equality at the diameter forces a pair of opposite vectors of maximal norm.

The assertion that *some* pair of opposite points realizes the diameter is different and holds for length two-spheres with a fixed-point-free isometric involution by Nikonorov’s theorem, recalled in (Bettiol and Lauret 2023, Theorem 1). Podobryaev (Podobryaev 2018) and Bettiol–Lauret (Bettiol and Lauret 2023) studied the failure of this existence assertion for Riemannian spheres of dimension at least three. In our embedded two-sphere the poles remain an opposite diametral pair.

# AI Usage

OpenAI Dot developed the explicit centrally symmetric cone construction and the intrinsic distance proof. The result uses no numerical experiment.

# AI Reviewers

An independent OpenAI reviewer checked the source and scope, the link arc estimates, the folding and planar development arguments for arbitrary paths, and the distinction from the earlier results on antipodal diameters.





Bettiol, Renato G., and Emilio A. Lauret. 2023. “Diameter and Displacement of Sphere Involutions.” *Matemática Contemporânea* 57: 23–31. <https://doi.org/10.21711/231766362023/rmc573>.





Podobryaev, Alexey V. 2018. “Antipodal Points and Diameter of a Sphere.” *Russian Journal of Nonlinear Dynamics* 14 (4): 579–81. <https://doi.org/10.20537/nd180410>.





Vı̂lcu, Costin. 2000. “On Two Conjectures of Steinhaus.” *Geometriae Dedicata* 79: 267–75. <https://doi.org/10.1023/A:1005265910153>.





Zamfirescu, Tudor. 2008. “Viewing and Realizing Diameters.” *Journal of Geometry* 88: 194–99. <https://doi.org/10.1007/s00022-007-1825-y>.





———. 2009. “Are Furthest Points Opposite?” Problem 16 in *Open Problem Session*, Banach Center Publications 84. <https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=6>.




