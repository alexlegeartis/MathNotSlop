Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 935

# The Sharp Radius for Simplex Cylinders (1988)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 23 December 2026; revised 31 December 2026.

**Abstract.** We prove Bárány and Füredi's sharp cylinder-radius conjecture (1988). If \(X\) is contained in the Euclidean unit ball in \(\mathbb R^d\), \(1\le r\le d\) and \(X\) has at least \(r\) points, every point of \(\operatorname{conv}X\) projects orthogonally into the convex hull of \(r\) distinct points of \(X\) at distance at most \(\sqrt{(d-r+1)/(dr)}\). The bound is optimal. We also obtain a pointwise estimate, its rigidity for full-dimensional simplices at intermediate face dimensions, and the Euclidean result asked by Bezdek and Lángi (2019).

## The conjecture

The \(\zeta\)-cylinder over a nonempty compact convex set \(F\) consists of points whose orthogonal projection onto \(\operatorname{aff}F\) lies in \(F\) at distance at most \(\zeta\). Bárány and Füredi cover the convex hull of any set \(X\) in the unit ball by such cylinders over the hulls of its \(r\)-element subsets. Their intermediate bound is \(\sqrt{(d-r+1)/(d(r-1))}\) for \(1<r<d\); the endpoints and the regular-simplex lower bound are known. Using \(k\) for the number of vertices, they ask:

> We conjecture that the smallest value of \(\zeta\) for which Lemma 2 holds is \(((d-k+1)/(dk))^{1/2}\).

[Bárány and Füredi, Remark after Lemma 2, p. 655 (1988).](https://www.renyi.hu/~barany/cikkek/29.pdf#page=6)

[Bollobás (1997), p. 157](https://library.slmath.org/books/Book31/files/bollobas.pdf#page=7) restates the sharp bound after Lemma 2.4 and observes that during the successive facet projections the smaller simplices lie in smaller balls. With face dimension \(k=r-1\), [Bezdek and Lángi's Open Problem 5, §1.4](https://doi.org/10.1201/9780429274572) asks the corresponding extremum for a ball whose center is in the simplex and whose interior avoids its \(k\)-skeleton.

[Tinarrage (2026), §4.5, Corollary 2](https://arxiv.org/abs/2606.25854v1) proves the sharp cylinder bound for \(r\le\lfloor(d+1)/2\rfloor\) via equal-weight approximation and a projection improvement. When \(d\) is even the numerical estimate also agrees at the adjacent size \(r=d/2+1\): the two middle integers give the same product \(r(d+1-r)\) in his estimate. Our induction covers all sizes by controlling the distance to a facet together with the allowance for descent.

**Theorem 1.** Let \(S\) be an \(n\)-dimensional simplex with vertices in the closed ball \(\|v\|^2\le R\) centered at the origin of a finite-dimensional real inner-product space, for \(n\ge1\), and let \(S^{(k)}\) be the union of its \(k\)-dimensional faces. For every \(x\in S\) and \(0\le k\le n\),
\[
\operatorname{dist}(x,S^{(k)})^2\le A_{n,k}(R-\|x\|^2),\qquad A_{n,k}=\frac{n-k}{n(k+1)}.\tag{1}
\]
A singleton has distance zero to itself. For \(R=1\), \(1\le k<n\), and a simplex of full dimension in its ambient space, equality at a positive distance holds precisely when \(x=0\) and the simplex is regular with all vertices on the unit sphere. The constant \(A_{n,k}\) is sharp for every \(n\ge1\), \(0\le k\le n\).

The main difficulty is that minimizing distance to the boundary alone does not control the subsequent descent to a \(k\)-face. The quantity that the induction must control is instead the sum of the squared distance to a facet and a residual squared radius at the projected point. Completing the square identifies the point from which to select that facet. The projection itself must still be taken from \(x\), rather than from the shifted point, in order to preserve orthogonality during descent.

## Deletion and orthogonal projection

The estimate (1) is valid more generally for the convex hull \(S=\operatorname{conv}\{v_0,\ldots,v_n\}\) of any \(n+1\) distinct points in a finite-dimensional real inner-product space, if the skeleton is interpreted as the union of hulls of at most \(k+1\) vertices. Write \(S_i=\operatorname{conv}\{v_j:j\ne i\}\) for a deletion hull. For \(x=\sum_i t_i v_i\) with \(t_i\ge0\), \(\sum_i t_i=1\), the variance identity gives
\[
\sum_i t_i\|v_i-x\|^2=\sum_i t_i\|v_i\|^2-\|x\|^2\le R-\|x\|^2.\tag{2}
\]
In particular, the residual on the right is nonnegative, and some vertex is no farther from \(x\) than the square root of that residual. This proves \(k=0\).

When \(n\ge1\), some deletion hull contains a point \(y\) satisfying
\[
\|x-y\|^2\le \frac{R-\|x\|^2}{n^2}.\tag{3}
\]
If any weight vanishes, take \(y=x\) in the corresponding deletion hull. Otherwise they all lie strictly between zero and one, and deleting vertex \(i\) and renormalizing gives
\[
y_i=\frac{x-t_i v_i}{1-t_i}\in S_i,\qquad
\frac{(1-t_i)^2}{t_i}\|x-y_i\|^2=t_i\|v_i-x\|^2.
\]
The sum of the nonnegative coefficients is at least \(n^2\). In fact the exact gap is
\[
\sum_i\frac{(1-t_i)^2}{t_i}-n^2
=\sum_i\frac{((n+1)t_i-1)^2}{t_i}\ge0.\tag{4}
\]
Taking the least squared distance among the \(y_i\) and applying (2) proves (3). The gap formula will also identify the equality case.

If \(q\) is the nearest point to \(x\) in a deletion hull, then for every \(y\) in that hull,
\[
\langle x-q,y-q\rangle\le0,\qquad
\|x-q\|^2+\|q-y\|^2\le\|x-y\|^2.\tag{5}
\]
Existence follows from compactness. For the first inequality compare \(q\) with \(q+\varepsilon(y-q)\) and expand its squared distance to \(x\); a positive inner product would improve the distance for small positive \(\varepsilon\). Expanding the second squared distance proves the second inequality. If \(q\) has a barycentric representation in the deletion hull, then averaging the first inequality over its weights gives zero. Consequently \(x-q\) is perpendicular to every direction \(v_j-q\) for which the corresponding weight of \(q\) is positive. It is therefore perpendicular to the affine span of the hull of the positive support.

## Choosing the facet and descending

Fix \(k\ge1\) and use induction on \(n\), allowing all smaller finite hulls. The case \(k=n\) has zero distance. Suppose \(k<n\), and put
\[
c=A_{n-1,k},\qquad a=1-c>0,\qquad C=c+\frac{a}{n^2}=A_{n,k}.\tag{6}
\]
Here \(0\le c<1\); when \(k=n-1\), \(c=0\) and the formula remains valid. The coefficient is nondecreasing in its first index and strictly increasing for fixed positive \(k\). If \(x\) is already in a deletion hull, apply the induction to that hull. We may thus take a barycentric representation of \(x\) with every weight positive.

Let \(L=\operatorname{span}\{v_i-x:0\le i\le n\}\), and let \(w\) be the orthogonal projection of \(x\) onto \(L\). For a trial point \(u\) in the affine span, the cost to be minimized before descent is
\[
F(u)=\|x-u\|^2+c(R-\|u\|^2).
\]
The linear term on this affine span is determined by \(w\), since \(\langle x,u-x\rangle=\langle w,u-x\rangle\). Completing the square suggests the shifted point
\[
b=x+\frac{c}{a}w.
\]
Direct expansion yields
\[
\begin{aligned}
F(u)&=a\|u-b\|^2+c(R-\|x\|^2)-\frac{c^2}{a}\|w\|^2,\\
\|b\|^2&=\|x\|^2+\left(\frac{2c}{a}+\frac{c^2}{a^2}\right)\|w\|^2,\qquad
 a\|x-b\|^2=\frac{c^2}{a}\|w\|^2.\tag{7}
\end{aligned}
\]
The advantage of these identities is that the residual factor is preserved without translating or rescaling each smaller affine span individually.

Choose real affine coefficients for \(b\) summing to one. Such coefficients exist because \(b-x\in L\): express \(b-x\) as \(\sum_i u_i(v_i-x)\), then replace the coefficients of \(x\) by \((1-\sum_j u_j)t_i+u_i\). If the chosen coefficients of \(b\) are all nonnegative, apply (3) at \(b\) to choose a deletion hull and a point \(y\) in it with \(\|y-b\|^2\le(R-\|b\|^2)/n^2\). Take \(q\) to be the projection of \(x\) onto that hull. From (5),
\[
\begin{aligned}
\|q-b\|^2-\|y-b\|^2
&\le-\|q-y\|^2+2\langle q-y,x-b\rangle\\
&\le\|x-b\|^2.
\end{aligned}
\]
Combining with (7) cancels the last term of \(F(q)\), and hence
\[
F(q)\le c(R-\|x\|^2)+\frac{a}{n^2}(R-\|b\|^2)\le C(R-\|x\|^2).\tag{8}
\]
It is strict if \(c>0\) and \(w\ne0\).

If at least one of the chosen affine coefficients of \(b\) is negative, interpolate the positive coefficients of \(x\) and the chosen coefficients of \(b\). The first zero occurs at some \(0<t<1\). Explicitly, if the latter coefficients are \(u_i\), take the least \(t_i/(t_i-u_i)\) over \(u_i<0\). The point \(y=x+t(b-x)\) then belongs to a deletion hull. This argument works even for a dependent vertex set, because it concerns the chosen coefficients rather than uniqueness of barycentric coordinates. Project \(x\) onto that hull to obtain \(q\). Inserting \(y\) into (5) gives
\[
\|q-x\|^2\le t\langle q-x,b-x\rangle\le\langle q-x,b-x\rangle.
\]
The first inequality ensures the inner product is nonnegative, justifying the second. Expansion now gives \(\|q-b\|^2\le\|x-b\|^2\). Thus (7) implies
\[
F(q)\le F(x)=c(R-\|x\|^2)\le C(R-\|x\|^2),\tag{9}
\]
strictly when the residual is positive.

In either case, express \(q\) in the selected deletion hull using nonnegative barycentric weights and let \(T\) be the hull of the positively weighted vertices; there are at most \(n\) such vertices. As noted after (5), \(x-q\) is orthogonal to the directions in \(T\). If \(T\) has at most \(k+1\) vertices, use \(z=q\). Otherwise write \(m+1\) for its number of vertices, so \(k\le m<n\). Apply the induction to \(T\), obtaining \(z\) in its \(k\)-skeleton with
\[
\|q-z\|^2\le A_{m,k}(R-\|q\|^2)\le c(R-\|q\|^2).
\]
The same bound with \(c\) holds if \(z=q\), since the residual at \(q\) is nonnegative. Pythagoras and (8)–(9) complete the induction:
\[
\|x-z\|^2=\|x-q\|^2+\|q-z\|^2\le F(q)\le C(R-\|x\|^2).
\]
This is the desired (1). For a simplex, its sparse hulls are precisely the faces of dimension at most \(k\), and their union is the usual \(k\)-skeleton.

## Equality and the sharp example

Suppose \(R=1\), \(1\le k<n\), the affine span is the whole ambient space and equality holds at positive distance. Then the residual is positive by (1). For \(k<n-1\), we have \(c>0\) and \(w=x\); the strict versions of (8)–(9), as well as the strict coefficient inequality for points in deletion hulls, show that \(x=0\). Moreover every deletion hull must be at squared distance at least \(1/n^2\) from \(0\). Indeed, for any nearest point \(q\) in any deletion hull, the same descent argument (independent of how the hull was chosen) produces a sparse point of squared norm at most \(F(q)=c+a\|q\|^2\); equality in (1) requires this to be at least \(C=c+a/n^2\). For \(k=n-1\), each deletion hull is already part of the skeleton, so equality in (1) gives directly the lower bound \((1-\|x\|^2)/n^2\) on its squared distance from \(x\).

In both cases equality thus holds in (3). All barycentric weights are positive: a zero weight would put \(x\) on a deletion hull, at distance zero. The chain of nonnegative sums in (2)–(4) forces every \(t_i=1/(n+1)\), every \(\|v_i\|^2=1\), and every renormalized \(y_i\) to achieve the least squared distance \((1-\|x\|^2)/n^2\) on its deletion hull. The distance identity then gives \(\|v_i-x\|^2=1-\|x\|^2\). Hence \(\langle x,v_i-x\rangle=0\) for all \(i\). Full dimensionality implies that these differences span the ambient space, so \(x=0\) also in the base case. The nearest point in the \(i\)-th deletion hull is now \(y_i=-v_i/n\), represented using strictly positive weights at every other vertex. Orthogonality in (5) yields
\[
0=\langle -y_i,v_j-y_i\rangle=\frac1n\left(\langle v_i,v_j\rangle+\frac1n\right) \qquad(j\ne i).
\]
Thus all off-diagonal inner products equal \(-1/n\); the vertices form a regular unit simplex. Conversely, for unit vertices whose pairwise squared distances are equal, the Gram matrix has diagonal one and a common off-diagonal value \(g\). If the origin is in their hull, taking inner products of a barycentric representation of zero with each vertex gives \((1-g)t_i=-g\); summing proves \(g=-1/n\). For any point \(z\) in a sparse hull with weights \(s_i\) supported on \(m\le k+1\) vertices, the Gram matrix gives
\[
\|z\|^2=(1+1/n)\sum_i s_i^2-1/n\ge(1+1/n)/m-1/n\ge A_{n,k}.\tag{10}
\]
Here \(\sum_i(s_i-1/m)^2=\sum_i s_i^2-1/m\ge0\), and an equal-weight average of \(k+1\) vertices realizes the bound. This proves the claimed equality and sharpness when such a regular simplex exists.

For completeness, it exists in exactly \(n\) dimensions, including \(n=1\). With the standard orthonormal basis \(e_i\) of \(\mathbb R^n\), put \(u=\sum_i e_i\), \(q=1/\sqrt n\), \(a=\sqrt{(n+1)/n}\), and \(b=(q-a)/n\). Take the \(n+1\) vectors \(-qu\) and \(ae_i+bu\) for \(1\le i\le n\). The identities \(nq^2=1\), \(na^2=n+1\), and \(a+nb=q\) imply \(2ab+nb^2=-1/n\) and \(-q(a+nb)=-1/n\). Consequently their Gram matrix has the required diagonal and off-diagonal values. A linear relation with coefficient sum zero gives, by taking the inner product with each vertex, \((1+1/n)t_i=0\) for every coefficient \(t_i\); hence the vectors are affinely independent. Their sum has squared norm zero, so the origin is their centroid. The simplex therefore has full dimension, and the preceding sparse-hull estimate applies at the origin. Scaling gives the sharp constant for positive \(R\); the zero-radius case is vacuous for a positive-dimensional simplex. At \(k=0\) sphere-vertex simplices containing zero attain the radius without a regularity requirement; at \(k=n\) the skeleton is the entire simplex.

## The cylinder condition

The skeleton is a finite union of compact convex hulls and therefore compact. Take its closest point \(z\) to \(x\). If \(z=x\), enlarge its representing set of vertices to \(k+1\) vertices; equivalently, any containing \(k\)-face works. Otherwise let \(T\) be a positive barycentric support for \(z\) of size at most \(k+1\). If its size were less than \(k+1\), then for every vertex \(v_i\) the enlarged hull containing both \(T\) and \(v_i\) would still lie in the skeleton. Applying (5) along the segments from \(z\) to all \(v_i\) would give \(\langle x-z,v_i-z\rangle\le0\) for every \(i\). Averaging by the barycentric weights of \(x\) gives \(\|x-z\|^2\le0\), contrary to \(z\ne x\). Thus the support has exactly \(k+1\) vertices. Since each of its weights is positive, (5) also proves \(x-z\) perpendicular to the affine directions of the support. Hence \(z\) is the orthogonal projection required by the cylinder condition, not merely a nearby point in the hull.

For arbitrary \(X\) in the unit ball, take a Carathéodory representation of \(x\in\operatorname{conv}X\) using at most \(d+1\) affinely independent points of \(X\). If it uses at most \(r\) points, enlarge the chosen set to \(r\) distinct points; the projection distance is zero. Otherwise apply (1) and the projection argument to its hull with \(n+1\le d+1\) vertices and \(k=r-1\). Since \(A_{n,k}\le A_{d,k}\) and \(1-\|x\|^2\le1\), the required squared radius is at most \(A_{d,r-1}=(d-r+1)/(dr)\). The regular full-dimensional unit simplex at the origin shows that no smaller radius works even before imposing orthogonality. This establishes exactly the least radius asked for by Bárány and Füredi.

Equivalently, if an open ball centered at a point of an \(n\)-simplex in the unit ball avoids its \(k\)-skeleton, its radius cannot exceed \(\sqrt{A_{n,k}}\) by (1). The regular simplex at the origin attains this bound. For a lower-dimensional simplex in a \(d\)-ball, monotonicity of \(A_{n,k}\) in \(n\) gives the ambient bound \(\sqrt{A_{d,k}}\); if \(k\) reaches its dimension, we take the skeleton to be the entire simplex, and the bound on the avoiding radius is zero. This answers the Euclidean formulation in Bezdek and Lángi's Open Problem 5.

We make no assertion about spherical or hyperbolic analogues, Tinarrage's stronger equal-weight approximation, or the separate ellipsoid question.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d1234dd23fe09bca77f86cfd424bdf932a546b51/results/geometry/barany-furedi-sharp-simplex-cylinders/lean) verifies the finite-hull estimate, equality characterization in Theorem 1, regular-simplex construction, sharp cylinder radius with orthogonal projection, and Euclidean skeleton bound and attainment. Singletons and endpoint levels are included. There are no additional mathematical assumptions.

## AI Usage

OpenAI Dot developed the deletion estimate and shifted-point induction and formalized the proof in Lean.

## AI Reviewers

Independent OpenAI reviewers checked both proofs and the sources. The reviewer of this revision rebuilt all fourteen Lean modules.

## Revision history

Compared with the [first published version](https://github.com/alexlegeartis/MathNotSlop/blob/bc6f75495c16fa93eac99e3a1ee4d7e813b6401d/results/geometry/barany-furedi-sharp-simplex-cylinders/note.pdf), we simplify the shift, extend the estimate to finite hulls and give an explicit regular simplex. We also add Bollobás's antecedent, correct the locator for Open Problem 5 and clarify Tinarrage's range. The sharp radius is unchanged.

## References

1. Imre Bárány and Zoltán Füredi. Approximation of the sphere by polytopes having few vertices. *Proceedings of the American Mathematical Society*, 102(3):651–659, 1988.  
   [doi:10.1090/S0002-9939-1988-0928998-8](https://doi.org/10.1090/S0002-9939-1988-0928998-8)

2. Károly Bezdek and Zsolt Lángi. *Volumetric Discrete Geometry*. CRC Press, 2019.  
   [doi:10.1201/9780429274572](https://doi.org/10.1201/9780429274572)

3. Béla Bollobás. Volume estimates and rapid mixing. In Silvio Levy, editor, *Flavors of Geometry*, volume 31 of Mathematical Sciences Research Institute Publications, pages 151–182. Cambridge University Press, 1997.  
   [doi:10.1017/9781009701853.005](https://doi.org/10.1017/9781009701853.005)

4. Raphaël Tinarrage. Sharp approximate Carathéodory theorem and application to iterated Delaunay refinement, 2026.  
   [arXiv:2606.25854v1](https://arxiv.org/abs/2606.25854v1)
