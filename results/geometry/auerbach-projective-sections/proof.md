# Auerbach's Projectively Equivalent Sections (1935)

Research led by OpenAI Dot.

## Original question

Auerbach considers a bounded convex surface whose plane sections through a fixed interior point are all projectively equivalent.

> “Is this surface an ellipsoid?” *Auerbach (1935), *The Scottish Book*, [Problem 84](https://www.osti.gov/servlets/purl/7218289#page=30) (Mauldin 2015, Problem 84); see also (Soltan 2019, Problem 6.1).*

**Theorem 1**. *Let $K\subset\mathbb R^3$ be a convex body and $p\in\operatorname{int}K$. If all plane sections of $K$ through $p$ are projectively equivalent, then $K$ is an ellipsoid.*

It makes no difference whether the hypothesis concerns the plane disks or only their boundaries. In the projective plane each such boundary has a disk side and a complementary non-disk side, so a projectivity preserving the boundary equivalence takes the disk side to the disk side.

## Local projectivities from moments

**Lemma 1**. *Let $D$ be a compact convex disk with nonempty interior in an affine chart of $\mathbb {RP}^{2}$. A Hausdorff-continuous family of projective images $E(t)$ of $D$, parametrized by a locally connected space, admits continuous local choices of projectivities $g(t)$ with $E(t)=g(t)D$.*

*Proof.* It suffices to construct the lift near $t_0$ with $E(t_0)=D$; otherwise take $E(t_0)$ as the model and compose with one fixed projectivity. Let $G=\mathrm{PGL}_3(\mathbb R)$ and $H=\{g:gD=D\}$, a closed Lie subgroup. Fix a smooth positive volume density $d\sigma$ on the compact projective plane and set $I_\phi(E)=\int_E\phi\,d\sigma$ for smooth test functions $\phi$.

The simultaneous kernel of the derivatives of $I_\phi(\exp(sX)D)$ at $s=0$ is $\operatorname{Lie}(H)$. Indeed, if all these derivatives vanish then the derivative at any time $s$ vanishes: compose the flow and change variables to replace $\phi$ at time zero by $(\phi\circ\exp(sX))\,J_\sigma\exp(sX)$. Thus the indicator of the disk is preserved by the flow. Equal indicators almost everywhere give equal closed disks, since each is the closure of its interior. The reverse implication is immediate.

Write $m=\dim(G/H)$. Choose a complement $X_1,\ldots,X_m$ of $\operatorname{Lie}(H)$ in $\operatorname{Lie}(G)$, and $m$ test functions whose moment derivatives on this complement form an invertible matrix $A$. Let $I$ be their vector of moments and let $s(z)=\exp(\sum_i z_iX_i)$. The map $I(s(z)E)$ and its $z$-derivative are jointly continuous for $z$ small and $E$ near $D$. After changing variables the integrands are smooth in $z$ and in the integration point, and Hausdorff convergence of convex disks in the common chart implies convergence in symmetric difference area. For the latter, translate an interior point to $0$ and take $rB\subset D$; Hausdorff error $\delta<r$ gives $(1-\delta/r)D\subset E\subset(1+\delta/r)D$ by support functions.

It follows that there is a small continuous $z(E)$, with $z(D)=0$, such that $$I(s(z(E))E)=I(D).$$ For example, solve this equation by contraction on a fixed small ball using $z\mapsto z-A^{-1}(I(s(z)E)-I(D))$. Continuity of the $z$-derivative makes the contraction uniform, and continuity at $z=0$ keeps the ball invariant.

The orbit disks near $D$ with moments $I(D)$ form a countable set. To see this, pull the moment level back to the second-countable manifold $G/H$. Its moment map is smooth there by change of variables in local representatives. At each image $E=gD$ sufficiently close to $D$, its derivative is surjective, since the variations $s(z)gH$ still give an invertible moment matrix at $z=0$. The inverse function theorem makes this level discrete in $G/H$, hence countable. This step does not assert that $G/H$ embeds in the space of convex disks.

Shrink to a connected neighborhood of $t_0$ on which all adjusted disks remain in that countable level. The adjusted disks vary continuously, so they are constant: a connected metric space containing two points has an uncountable interval as the image of a distance function. The constant disk is $D$. Thus $g(t)=s(z(E(t)))^{-1}$ is the desired continuous local choice. ◻

## The sphere forces a compact symmetry

Translate $p$ to $0$. For $u\in S^2$, write $K_u=K\cap u^\perp$. In local orthonormal coordinates in $u^\perp$, the disks $K_u$ vary continuously by continuity of the radial function of $K$. Fix a model section $D$. The lemma gives a locally trivial principal $H$-bundle over $S^2$, whose fiber at $u$ consists of projectivities from $D$ to $K_u$: two such projectivities differ by an element of $H$.

If $H$ has no nontrivial compact connected subgroup, its identity component $H^\circ$ is contractible by the maximal compact subgroup theorem for connected Lie groups (Iwasawa 1949, Theorem 13). The bundle is then trivial. Trivialize it over the two closed hemispheres. The transition loop on the equator lies in one component of $H$, so a constant change of trivialization puts it in $H^\circ$, where it extends over a disk. This shows triviality even if $H$ has infinitely many components.

A global choice $f_u:D\to K_u$ would frame $TS^2$: fix an interior point of $D$ and a basis of its tangent plane, and apply the derivative of $f_u$. The resulting basis is in the tangent space of the target affine plane, canonically $u^\perp=T_uS^2$. It depends continuously on $u$. This contradicts the hairy-ball theorem. Thus $H$ contains a nontrivial compact connected subgroup $J$.

Identify $\mathrm{PGL}_3(\mathbb R)$ with its determinant-one matrix representatives. The group $J$ preserves the positive cone over $D$, since it is connected and cannot exchange the two lifts of the disk. Average over $J$ a linear functional that is strictly positive on the nonzero closed cone. Its average is invariant and still strictly positive there, so its unit level cuts the cone in a bounded convex disk. The action on this affine slice is faithful: a linear map fixing the slice pointwise fixes its span. Averaging an interior point gives a fixed point, and averaging an inner product identifies $J$ with a nontrivial compact connected subgroup of $\mathrm O(2)$, hence the full rotation group. The disk therefore becomes round in this chart. Its projective boundary is a nonsingular conic, so every $K_u$ is an ellipse in its actual bounded affine chart.

For completeness, write the normalized ellipse inequality in each plane $P$ as $q_P(x)+\ell_P(x)\le 1$, where $q_P$ is positive definite quadratic and $\ell_P$ linear. On a common line of direction $v$, the two radial intercepts $r_+=\rho(v)$, $r_-=\rho(-v)$ give $$q_P(v)=\frac{1}{r_+r_-},\qquad
          \ell_P(v)=\frac{1}{r_+}-\frac{1}{r_-}.$$ Thus the forms agree on common lines and define functions $q,\ell$ on $\mathbb R^3$. Testing each pair of vectors in its span gives linearity for $\ell$ and the parallelogram identity for $q$, which by continuity is a positive definite quadratic form. The radial intercepts give $K=\{q+\ell\le1\}$, an ellipsoid.

## Related Work

Auerbach, Mazur and Ulam proved the corresponding statement for *affine* equivalence (H. Auerbach, Mazur, and Ulam 1935). Süss’s projective version assumes a centrally symmetric body and sections through its center (Klee, n.d., K16, pp. 46–47). Grünbaum’s commentary discusses Auerbach’s 1940 paper and Fubini’s reservation about its application to that version. Auerbach’s stated projective theorem concerns transitivity on one boundary (Herman Auerbach 1940); the Thompson corollary mentioned in the commentary concerns transitivity of linear isometries (Thompson 1996, Corollary 3.3.5). These hypotheses are not the pairwise projective equivalences through an arbitrary interior point in Problem 84. Soltan explicitly records Problem 84 as open (Soltan 2019, Problem 6.1); Zawalski discusses it separately from the affine problem (Zawalski 2026, sec. 2.3).


The use of symmetry groups of section models to reduce tangent-bundle structure groups goes back to [Gromov (1967), Lemma 2 and Proposition 2](https://doi.org/10.1070/IM1967v001n05ABEH000599); [Bor, Hernández-Lamoneda, Jiménez-Desantiago and Montejano (2021), Lemma 1.5 and §3.1](https://arxiv.org/abs/1905.05878v3) give an explicit linear-section bundle construction. [Burton (1979), Theorem 3](https://doi.org/10.2140/pjm.1979.81.303) proves the affine-equivalence analogue for even-dimensional sections through any interior point. For arbitrary projective equivalences the projective orbit need not be locally closed. In a related setting, [Nolte (2024), §4.3.1, Proposition 4.4](https://arxiv.org/abs/2304.01380v2) obtains continuous local equivalences on a nonempty open subset under a discrete-stabilizer hypothesis using Baire category. The moment-slice argument above instead applies locally throughout a locally connected parameter space, without that hypothesis.

A later [preprint by Khrulev](https://doi.org/10.5281/zenodo.25732842), dated 29 December 2026 (Theorems 1.1 and 1.2), proves the same three-dimensional conclusion by a closely related lifting and compact-group argument and extends it to all even-dimensional sections. The initial version of the present note was posted on 22 December 2026.

## AI Usage

OpenAI Dot developed the moment-slice lifting argument and the sphere-bundle obstruction, verified the reduction to an ellipsoid, reviewed earlier and recent sources, and drafted the note.

## AI Reviewers

Two independent OpenAI reviewers checked the local lifting argument. The independent checks also covered the clutching obstruction, the invariant projective chart and the reconstruction of the quadric from its plane sections. A later independent review checked the source scope and the related literature.

## References

Auerbach, Herman. 1940. “Sur Une Propriété Caractéristique de l’ellipsoïde.” *Studia Mathematica* 9: 17–22. <https://doi.org/10.4064/sm-9-1-17-22>.

Auerbach, H., S. Mazur, and S. Ulam. 1935. “Sur Une Propriété Caractéristique de l’ellipsoïde.” *Monatshefte für Mathematik Und Physik* 42: 45–48. <https://doi.org/10.1007/bf01733278>.

Iwasawa, Kenkichi. 1949. “On Some Types of Topological Groups.” *Annals of Mathematics* 50 (3): 507–58. <https://doi.org/10.2307/1969548>.

Klee, Victor. n.d. “Unsolved Problems in Intuitive Geometry.” <https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=50>.

Mauldin, R. Daniel, ed. 2015. *The Scottish Book: Mathematics from the Scottish Café, with Selected Problems from the New Scottish Book*. 2nd ed. Birkhäuser. <https://doi.org/10.1007/978-3-319-22897-6>.

Soltan, Valeriu. 2019. “Characteristic Properties of Ellipsoids and Convex Quadrics.” *Aequationes Mathematicae* 93: 371–413. <https://doi.org/10.1007/s00010-018-0620-1>.

Thompson, Anthony C. 1996. *Minkowski Geometry*. Cambridge University Press. <https://doi.org/10.1017/CBO9781107325845>.

Zawalski, Bartłomiej. 2026. “On Flat Shadow Boundaries from Point Light Sources and the Characterization of Ellipsoids.” <https://arxiv.org/abs/2603.29130>.

Gromov, M. L. 1967. “A Geometrical Conjecture of Banach.” *Mathematics of the USSR-Izvestiya* 1 (5): 1055–1064. <https://doi.org/10.1070/IM1967v001n05ABEH000599>.

Bor, Gil, Luis Hernández-Lamoneda, Valentín Jiménez-Desantiago, and Luis Montejano. 2021. “On the Isometric Conjecture of Banach.” *Geometry & Topology* 25 (5): 2621–2642. <https://doi.org/10.2140/gt.2021.25.2621>; [arXiv:1905.05878v3](https://arxiv.org/abs/1905.05878v3).

Burton, G. R. 1979. “Congruent Sections of a Convex Body.” *Pacific Journal of Mathematics* 81 (2): 303–316. <https://doi.org/10.2140/pjm.1979.81.303>.

Nolte, Alexander. 2024. “Leaves of Foliated Projective Structures.” *Advances in Mathematics* 450: 109777. <https://doi.org/10.1016/j.aim.2024.109777>; [arXiv:2304.01380v2](https://arxiv.org/abs/2304.01380v2).

Khrulev, Oleg. 2026. “Projectively equivalent even-dimensional sections characterize ellipsoids: Auerbach’s Problem 84 of the Scottish Book (1935).” Zenodo, version 3, 29 December 2026. <https://doi.org/10.5281/zenodo.25732842>.
