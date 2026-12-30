# Convex fibre contractions characterize ellipsoids up to their boundary (2001)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

Convexity of all barycentric fibre contractions of a bounded measurable set of positive volume characterizes the sets lying between the interior and closure of a unique solid ellipsoid. It suffices to test a sequence of shrinking contractions in each line direction. This resolves Fischer and Slodkowski’s 2001 conjecture with the necessary boundary qualification and gives a counterexample to its literal open-or-closed ellipsoid formulation.

## Original problem and scope

[Fischer and Slodkowski, Conjecture 6.8, p. 508 (2001)](https://journalofconvexanalysis.com/articles/jca08026/jca08026.pdf#page=20) ask (paraphrased):

> If a bounded measurable set of positive measure has convex barycentric fibre contractions in every nonzero proper subspace and for every contraction parameter $0<r<1$, must it be an ellipsoid?

Their definition on p. 506 uses the centroid $b_Y$ of the positive-measure section $B\cap Y$, for $B\subset\mathbb R^n$, $n\ge2$, where $Y$ is an affine coset of a nonzero proper subspace $X$:
$$
 C_{X,r}(B)=\bigcup_{\substack{Y\in\mathbb R^n/X\\|B\cap Y|_{\dim X}>0}}
 \bigl[b_Y+r((B\cap Y)-b_Y)\bigr].
\tag{1}
$$
Only measurable sections of positive relative Lebesgue measure enter the union; in particular, zero-measure fibres are omitted, not replaced by points. This is the natural interpretation of the source's centroid definition on arbitrary Lebesgue measurable sets. For all sets classified below, every section is measurable. Neither closedness nor convexity of $B$ is assumed in the question. The authors use the term “compact ellipsoids” explicitly in Theorem 6.11. The following result resolves the boundary convention as well as the geometric content of the conjecture.

## Theorem

For a bounded Lebesgue measurable set $B\subset\mathbb R^n$ of positive measure, $n\ge2$, the following are equivalent.

1. For every nonzero proper subspace $X$, all the contractions (1) with $0<r<1$ are convex.
2. In every line direction $u$ there is a sequence $r_j=r_j(u)\in(0,1)$ decreasing to zero such that each $C_{\mathbb Ru,r_j}(B)$ is convex.
3. There is a unique closed solid ellipsoid $K$ of nonempty interior such that
$$
 \operatorname{int}K\subseteq B\subseteq K.
\tag{2}
$$

In particular $K=\overline B$. The original conclusion holds for compact sets or if sets are identified up to Lebesgue-null sets, but is false if a literal open or closed ellipsoid is required without a boundary convention.

## Recovering the convex body

The implication 1⇒2 is immediate. Assume 2. Fix a unit vector $u$. Write points as $z+tu$ with $z\in H=u^\perp$ and $t\in\mathbb R$. Put
$$
F_z=\{t:z+tu\in B\},\qquad D=\{z: F_z\text{ is measurable of positive length}\}.
$$
By Fubini, the set of points of $B$ on omitted fibres is Lebesgue-null, and $D$ has positive $(n-1)$-measure. For $z\in D$ write $\ell(z)=\inf F_z$, $h(z)=\sup F_z$, and let $m(z)$ be its one-dimensional centroid. Each $F_z$ is an interval: fix one $r=r_j>0$ for which the contraction is convex; its intersection with $z+\mathbb Ru$ is the affine image of $F_z$ under $t\mapsto (1-r)m(z)+rt$, so convexity on a line and invertibility imply $F_z$ is convex. It is bounded with positive length, hence contains the open interval between its endpoints and may independently include either endpoint. In particular $m(z)=(\ell(z)+h(z))/2$.

Projection of the convex contraction onto $H$ is exactly $D$; thus $D$ is convex. Its positive measure gives nonempty interior in $H$. The lower and upper endpoint functions of the contracted fibres, for the values $r_j$, are
$$
 \ell_r(z)=r\ell(z)+(1-r)m(z), \qquad
 h_r(z)=rh(z)+(1-r)m(z).
$$
Convexity of the contracted set implies $\ell_r$ is convex and $h_r$ concave on $D$. This remains true if the original intervals omit endpoints: approximate lower and upper endpoints by points in the fibres, use the segment in the convex set and pass to limits at a fixed convex combination of the two base points. Let $r_j\to0$ in these pointwise Jensen inequalities. Thus $m$ is both convex and concave, satisfying the affine interpolation identity for all $z,z'\in D$ and every real $s\in[0,1]$.

Because $D$ has nonempty interior, $m$ is the restriction of an affine functional $m_H:H\to\mathbb R$. For clarity, choose an affinely independent simplex of dimension $n-1$ within $D$; interpolate $m$ at its vertices. The interpolation identity makes $m$ agree with that affine functional on the simplex. For any additional $z\in D$, choose an interior point $z_0$ of the simplex and choose small positive $s$ so that $(1-s)z_0+sz$ is in the simplex. The same identity forces equality at $z$.

Define the union of positive fibres
$$
 S_u=\{z+tu:z\in D,\ t\in F_z\}.
$$
It is a subset of $B$ and agrees with $B$ almost everywhere by Fubini (the exceptional nonmeasurable sections are confined to a null cylinder). For any fixed $r=r_j$, the map
$$
 T_{u,r}(z+tu)=z+[(1-r)m_H(z)+rt]u
\tag{3}
$$
is an invertible affine map on $\mathbb R^n$. Its image of $S_u$ is exactly $C_{\mathbb Ru,r}(B)$, since (3) uses the original fibre centroid and the source excludes zero-length fibres. Consequently $S_u$ itself is convex. 
The set $S_u$ is positive-volume and bounded, so it has nonempty interior and its closure $K_u$ is a compact convex body. The boundary of a full-dimensional convex body is null, and a convex set with nonempty interior contains the interior of its closure (standard elementary convexity, or take a small simplex around an interior point with vertices in the original set). Therefore $K_u=S_u=B$ almost everywhere. Two compact convex bodies with nonempty interiors that agree a.e. are equal, since each is the closure of its interior and the interior is contained in their common essential support. Let $K$ be this common body for all $u$. This needs no assumption of compactness or convexity on $B$.

## The ellipsoid step

For fixed $u$, let $\Omega=\operatorname{int}(P_HK)$. Every $z\in\Omega$ has a positive-length closed chord in $K$. Its endpoints $\ell_K(z),h_K(z)$ are respectively finite convex and concave functions, continuous on $\Omega$. Since $B=K$ almost everywhere, Fubini gives equality of their fibre sets up to one-dimensional null sets for almost every $z$; for almost every $z\in\Omega$ this is an active fibre of $B$, and the midpoint of the $K$-chord equals $m_H(z)$. The midpoint $(\ell_K+h_K)/2$ is continuous on $\Omega$, so equality holds everywhere there. Hence the affine reflection
$$
 R_u(z+tu)=z+[2m_H(z)-t]u
\tag{4}
$$
preserves each such $K$-chord and maps $K$ to itself by closure: every point of $K$ is a limit of interior points whose projections belong to $\Omega$. Since (4) is an involution, preservation is onto.

At this point the classical Bertrand–Brunn–Blaschke–Busemann characterization by parallel-chord midpoints applies (see Related Work). For completeness, let $c$ be the centroid of $K$, and
$$
 M=\frac1{|K|}\int_K (x-c)(x-c)^\top\,dx
$$
its positive-definite covariance matrix. Each affine bijection (4) preserves normalized volume, hence fixes $c$, and its linear part $L_u$ satisfies $L_u M L_u^\top=M$. In whitened coordinates $w=M^{-1/2}(x-c)$, the conjugate $O_u=M^{-1/2}L_u M^{1/2}$ is orthogonal. Since (4) fixes an affine hyperplane pointwise and negates the difference along each chord parallel to $u$, its linear part is an involution with one-dimensional minus eigenspace $\mathbb R u$; the plus eigenspace is an $(n-1)$-plane. Thus $O_u$ is the orthogonal reflection with minus eigenspace $\mathbb R M^{-1/2}u$. These are all directions as $u$ varies. The whitened body is invariant under every orthogonal reflection and so under the entire orthogonal group (or just note a single such reflection maps any two vectors of equal length to one another). A compact full-dimensional convex set with all these symmetries is a centered ball: take a point of maximal radius, whose entire sphere lies in the body; its convex hull is the ball, and maximality gives the reverse inclusion. Therefore $K$ is a solid ellipsoid.

## Pointwise recovery

For any fixed point $p\in\mathbb R^n$, applying polar integration centered at $p$ to the null symmetric difference $B\triangle K$ shows that for almost every unit direction $v$, the sets
$$
 \{t>0:p+tv\in B\},\qquad \{t>0:p+tv\in K\}
$$
differ by a one-dimensional null set. This follows since the radial integral uses weight $t^{n-1}>0$ for all $t>0$; intersect the full-measure direction set with its negative to obtain the same assertion on the line with $t<0$.

If $p\in\operatorname{int}K$, choose such a line. Both positive and negative sufficiently small radii lie in $K$, so there are points of $B$ on both sides of $p$ and the fibre has positive measure. By the first step, the fibre is an interval. Thus $p\in B$.

If $p\notin K$ and $p\in B$, choose a direction from the nonempty open cone of rays starting at $p$ and intersecting $\operatorname{int}K$, also satisfying the radial null-set property. Such a cone exists because any open ball in $\operatorname{int}K$ subtends a nonempty open angular set, and this has positive spherical measure. Choose a point $q\in B\cap\operatorname{int}K$ on the ray from the positive-measure intersection. The fibre contains $p,q$ and is positive. Its convexity forces $[p,q]\subset B$; however the closedness of $K$ and $p\notin K$ give an initial segment of positive length outside $K$, contradicting radial almost-everywhere equality. Hence $B\subset K$.

This proves (2), both inclusions genuinely pointwise. The conclusion is pointwise, not an assertion that arbitrary Lebesgue-null modifications preserve the contraction condition.

## Converse in all subspace dimensions

Suppose $\operatorname{int}K\subseteq B\subseteq K$ with $K$ a closed ellipsoid. Fix any nonzero proper $X$ and $0<r<1$. A coset $Y$ intersecting $\operatorname{int}K$ has full-dimensional ellipsoidal section $K\cap Y$ in $Y$ and its $k$-dimensional boundary is null. Thus $B\cap Y$ is measurable and has exactly the same $k$-volume and centroid as $K\cap Y$. If $Y$ misses the interior, strict convexity of $K$ implies $K\cap Y$ has at most one point (otherwise the open segment between two distinct points is in the interior). Then it is not a positive-measure fibre. This verifies the source's definition for every coset, including tangencies.

The centroids of the ellipsoidal sections are affine functions of the complementary coordinate: move the center to zero and write $K=\{x+y: q(x+y)\le1\}$, $x\in X,y\in X^\perp$, where $q$ is a positive-definite quadratic form. For fixed $y$, complete the square in $x$; the center is $x_0(y)=-Q_{XX}^{-1}Q_{XY}y$, with positive-definite invertible $Q_{XX}$. The map
$$
 T_{X,r}(x+y)=y+r x+(1-r)x_0(y)
\tag{5}
$$
is globally invertible affine (restore the center translation if needed). On every active fibre it is the map in (1). The contracted set therefore satisfies
$$
 \operatorname{int}(T_{X,r}K)\subseteq
 C_{X,r}(B)\subseteq T_{X,r}K.
$$
The body $T_{X,r}K$ is another strictly convex ellipsoid, and every set lying between its interior and its closure is convex: for any two distinct points of the set their open segment lies in the interior of the ellipsoid. Hence $C_{X,r}(B)$ is convex, proving 3⇒1 and the theorem.

Finally, the literal counterexample $B=\{x:|x|<1\}\cup\{e_1\}$ is neither an open ellipsoid nor a compact/closed solid ellipsoid (and not an ellipsoidal surface as it has positive volume). It satisfies the contraction hypothesis for every $X,r$. The source conjecture is consequently correct modulo boundary or under compactness, and false as a literal ordinary point-set ellipsoid assertion without that qualification. Moreover, $K=\overline B$ is unique.


## Related Work

The characterization of a convex body by the planarity of the midpoints of each family of parallel chords is classical, going back to Bertrand, Brunn, Blaschke and Busemann; see Meyer and Reisner [2, Lemma 3 and remark] and Soltan [3]. Meyer and Reisner [4] treat the location of centroids of higher-dimensional parallel sections of convex bodies. More recently, Milman, Shabelman and Yehudayoff [5, Theorem 7.8, p. 546] adapted a local version of Soltan's criterion to compact equi-graphical sets, including Lipschitz star bodies. These theorems impose convexity or other geometric regularity hypotheses. The result here starts with an arbitrary bounded measurable set and obtains a convex body from the contraction hypothesis; the exact pointwise recovery and the converse for arbitrary boundary subsets complete the characterization. Fischer and Slodkowski's later work [6, Theorem 1.12] restates their compact-ellipsoid integral-mean comparison, rather than a criterion involving fibre contractions.

## AI Usage

OpenAI Dot developed the fibre-contraction characterization, including the pointwise recovery and the converse, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original problem, the proof in every dimension, the boundary cases and related prior work.

## References

1. Pal Fischer and Zbigniew Slodkowski. [Monotonicity of the integral mean and convex functions](https://journalofconvexanalysis.com/articles/jca08026/jca08026.pdf#page=20). *Journal of Convex Analysis* 8(2), 489–509 (2001). [DOI](https://doi.org/10.68381/jca08026).
2. Mathieu Meyer and Shlomo Reisner. [Ellipsoids are the only local maximizers of the volume product](https://arxiv.org/abs/1812.11607). *Mathematika* 65(3), 500–504 (2019). [DOI](https://doi.org/10.1112/S0025579319000056).
3. Valeriu Soltan. [Convex solids with planar midsurfaces](https://doi.org/10.1090/S0002-9939-07-09125-3). *Proceedings of the American Mathematical Society* 136(3), 1071–1081 (2008). [DOI](https://doi.org/10.1090/S0002-9939-07-09125-3).
4. Mathieu Meyer and Shlomo Reisner. [Characterizations of ellipsoids by section-centroid location](https://doi.org/10.1007/BF00147465). *Geometriae Dedicata* 31(3), 345–355 (1989). [DOI](https://doi.org/10.1007/BF00147465).
5. Emanuel Milman and Shahar Shabelman and Amir Yehudayoff. [Fixed and periodic points of the intersection body operator](https://arxiv.org/abs/2408.08171). *Inventiones Mathematicae* 241(2), 509–558 (2025). [DOI](https://doi.org/10.1007/s00222-025-01342-z).
6. Pal Fischer and Zbigniew Slodkowski. [Mean-value inequalities for convex functions and the Chebysev-Vietoris inequality](https://journalofconvexanalysis.com/articles/jca21021/jca21021.pdf). *Journal of Convex Analysis* 21(2), 415–424 (2014). [DOI](https://doi.org/10.68381/jca21021).
