# The question

Soltan asked whether a convex solid $K\subset\mathbb R^n$ must be a cone or a solid convex quadric if every closed orthogonal projection of $K$ on a plane of a fixed dimension $2\le r\le n-1$ is a solid convex quadric (Soltan 2019, sec. 7, Problem 7.1, p. 17 of the author manuscript). The paper appeared online on 18 December 2018 and in its journal issue in 2019. We require the hypothesis only for projections that are closed. A cone may have an arbitrary apex; no converse for arbitrary cones is asserted. We use Soltan’s convention for convex quadrics, including slabs and halfspaces and the cylinder versions of ellipsoids, elliptic paraboloids, and convex hyperboloid sheets. The bounded ellipsoid case was known (Soltan 2019, sec. 7, Theorem 7.1).



**Theorem 1**. *Let $K\subset\mathbb R^n$ be closed, convex and full-dimensional, and fix $2\le r<n$. If each closed orthogonal projection of $K$ to an $r$-plane is a solid convex quadric, then $K$ is a translated convex cone or a solid convex quadric.*



# Closed projections and the support graph

Write $K=K_0+L$, where $L$ is the lineality space of the recession cone of $K$, $V=L^\perp$, and $K_0=K\cap V$. Translation by $L$ preserves $K$, so $K_0$ is closed, line-free and full-dimensional in $V$. If $m=\dim V$ is at most one, the result follows from the classification of closed full-dimensional convex sets in dimension at most one. For $m=2$, project onto an $r$-plane containing $V$ and otherwise lying along $L$. The projection is $K_0$ plus an $(r-2)$-dimensional subspace of $L$; the canonical forms of convex quadrics immediately give the claim. Assume $m\ge3$.

Let $h$ be the extended-real support function of $K_0$, and $D=\operatorname{int}_V\operatorname{dom}h$. Since the recession cone of $K_0$ is pointed, its polar has an interior direction, strictly negative on each nonzero recession vector. Such a direction and a neighborhood of it have finite support value. In fact, if $x_j\in K_0$ goes to infinity in norm, every subsequential limit of $(x_j-x_0)/\|x_j-x_0\|$ is a unit recession vector: closedness gives the ray from $x_0$, and limits of convex combinations move the ray to every point of $K_0$. Thus $D$ is nonempty. Every $w\in D$ is strictly negative on each nonzero recession vector $c$ (perturb $w$ towards $c$ inside $D$).

If $W\subset V$ meets $D$, the projection $P_WK_0$ is closed. Otherwise a convergent sequence of projected points without a limit in the projection would have unbounded preimages; normalizing them gives a nonzero recession vector in $W^\perp$, impossible for a $w\in D\cap W$. The projection is line-free because its support is finite on a relatively open subset of $W$. For every two-plane $F\subset V$ meeting $D$, extend $F$ to a $k$-plane $W\subset V$ with $k=\min(r,m)$, and complete $W$ to an $r$-plane with $r-k$ directions in $L$. The original hypothesis applies to its closed projection $P_WK_0+L'$. Quotienting its lineality $L'$ in the canonical forms shows that $P_WK_0$ is a line-free solid convex quadric.

Up to a linear term and invertible linear coordinates, the four line-free support models on the interior of their domains are $$\begin{array}{c|c|l}
 &\text{support}&\text{domain interior}\\ \hline
 \text{ellipsoid}&\sqrt{Q}&\text{all directions; }Q>0\text{ off }0\\
 \text{paraboloid}&R(x)/t&t>0;\ R\text{ positive definite}\\
 \text{hyperboloid sheet}&-\sqrt{Q}&\text{one component of }Q>0;\ Q\text{ Lorentzian}\\
 \text{elliptic cone}&0&\text{interior of the polar cone}.
 \end{array}$$ Here $Q$ is quadratic; a Lorentzian form has one positive and all remaining eigenvalues negative. These formulas follow by maximizing a linear functional over the ball, the epigraphs of $\|x\|^2$ and $\sqrt{1+\|x\|^2}$, and the cone. The canonical list is (Soltan 2019, Corollary 2.1). The same models restrict to $F$: an elliptic form stays positive definite, a Lorentzian form on a plane containing a timelike direction has signature $(1,1)$, and in the paraboloid case the numerator is positive on the nonzero directions with $t=0$. In particular these formulas prescribe the full relative domain interior, and not only a local graph. This interior is $D\cap F$. Indeed a point of $\partial D$ has a supporting hyperplane for $\overline D$ whose functional restricts nontrivially to any plane through that point and an interior point, so it cannot be in the relative interior of the sliced domain.

# Linewise conics give a global quadric



**Lemma 1**. *Let $f$ be a continuous convex function on an open convex set $U\subset\mathbb R^d$. Suppose its restriction to each affine line is affine or a nondegenerate analytic conic graph with positive second derivative. Then the graph of $f$ lies on one polynomial of total degree at most two.*





*Proof.* We first show by induction that $f$ is real analytic and locally algebraic. The case $d=1$ is immediate. Unless $f$ is affine, there is a nonaffine line through every point $p$: if all the line restrictions through $p$ were affine, its convex directional derivative at $p$ would be odd and sublinear, hence linear, and these line restrictions would make $f$ affine. Use a nonaffine line as a coordinate axis. Fix five distinct values $t_i$ along it inside a coordinate box around $p$. Their graph points are in general position (no three collinear), and remain so on neighboring parallel lines by continuity. They determine the conic uniquely: any two distinct conics through all five would have a common component by Bézout, and no union of two lines contains the five points. Fix a nonzero coefficient for normalization and solve the resulting rank-five linear system. The coefficients are analytic algebraic functions of the lateral coordinates by induction on the five cross-slices. The derivative of the conic equation in its graph-value variable is nonzero at $p$, since the nondegenerate conic there is an analytic graph, with no vertical tangent. The implicit function theorem gives analyticity. The coefficients generate a finite algebraic extension of the lateral rational function field, so the resulting branch is itself algebraic.

Choose a primitive complex-irreducible polynomial $P(x,z)$ for the graph germ. It can be taken real: the unique monic minimal polynomial of the real germ over $\mathbb C(x)$ is invariant under conjugation. Analytic continuation gives $P(x,f(x))=0$ on $U$, and there is a real open part of the graph where $\partial_zP\ne0$ by characteristic zero and minimality. The projection of $\{P=0\}$ to the base is dominant. Intersect the base successively with generic real affine hyperplanes until it is a line, keeping a piece of this open graph. At each step with base dimension at least two, Bertini irreducibility for the dominant projection gives irreducibility of the pullback of a generic hyperplane (Poonen and Slavov 2022, Theorem 1.8). The hypotheses apply to the affine projection followed by inclusion into projective space; even if some fibers jump, the exceptional parameters lie in a proper algebraic set. The condition that the real hyperplane meet the open graph patch is open in real parameter space, hence compatible with genericity. Dominance persists on each slice because the projected graph contains an open set. Degree is preserved: the highest homogeneous part would vanish on the underlying linear hyperplane only if a corresponding linear polynomial divided it. No slice equation is a nontrivial power, since its $z$-derivative is nonzero on the retained graph. The final irreducible plane equation therefore has the same degree as $P$. It shares a graph arc with an affine line or conic by hypothesis and hence a polynomial factor by Bézout. Its degree is at most two. ◻



# The natural support domain cannot be clipped

We will use that the supporting halfspaces with normals in $D$ determine $K_0$. If a finite support direction $u$ strictly separates a point from $K_0$, then $(1-\epsilon)u+\epsilon w\in D$ for $w\in D$ and small positive $\epsilon$ also separates it, by convexity of $h$.

If $K_0$ is bounded, all the chosen projections are ellipsoids. On every two-plane the odd part of $h$ is linear and its squared even part is quadratic. Thus the odd part is globally linear (test any two directions together), and the squared even part satisfies the parallelogram identity globally and is a positive definite quadratic form. This recovers the classical ellipsoid conclusion.

If $K_0$ is unbounded, take a nonzero recession vector $c$. The chart $-\langle c,u\rangle=1$ cuts $D$ in an open convex set; each affine line in that chart comes from a two-plane $F$ as above. The lemma gives a degree-at-most-two graph relation there. An affine graph makes $h$ linear on $D$, giving a translated cone by support reconstruction. Otherwise homogenization gives an irreducible quadratic relation $$a h(u)^2+2b(u)h(u)+Q_0(u)=0,$$ where $b$ is linear and $Q_0$ quadratic. Homogenization does not create factors: any factor would survive dehomogenization unless it was the chart coordinate itself, which cannot divide the homogenized polynomial of the given degree.

#### Perspective.

If $a=0$, the denominator $b$ is nonzero on $D$, for otherwise $Q_0$ vanishes along an open subset of $b=0$ by the relation and is divisible by $b$. Choose its sign and call the resulting linear coordinate $t>0$. After subtracting a linear function we have $h=R(x)/t$ with $R$ a nonzero positive-semidefinite quadratic form (use convexity on $t=1$). The natural domain interior is $U_0=\{t>0\}$. If $D$ were a proper subset, choose $u\in\partial D\cap U_0$ and $w\in D$ for which $x(u)/t(u)$ and $x(w)/t(w)$ differ modulo $\ker R$. On $F=\operatorname{span}(u,w)$ the support relation is then a nondegenerate perspective conic. It agrees with the known projection graph on an open wedge. The conic equations must coincide up to a scalar; for example, the coefficient of the square of the value variable rules out the two square-root classes. The projection’s natural domain contains $u$, since its denominator has the same sign at $u$ and $w$. This contradicts $u\in\partial D$ and $F\cap D\ne\varnothing$. Hence $D=U_0$. Reconstruction over $(x,1)$ gives $s\le R(x)-x\cdot y$ for all $x$. Full dimensionality rules out a nullspace of $R$ (it would force $y$ orthogonal to that nullspace). With $R(x)=x^\top A x$ the result is the parabolic hypograph $s\le-y^\top A^{-1}y/4$.

#### Square roots.

If $a\ne0$, complete the square and subtract a linear function, giving $h=\pm\sqrt Q$. Irreducibility gives rank $Q\ge2$. The form is positive on $D$: if $h^2=Q$ vanished at an interior point, comparison of first and second Taylor orders of the analytic $h$ there would make $Q$ a linear square. The sign is fixed on $D$. Writing $B_Q$ for the polarization of $Q$, convexity requires $$\pm\bigl(Q(u)Q(v)-B_Q(u,v)^2\bigr)\ge0.$$ At a fixed $u\in D$, decompose $v$ along $u$ and its $B_Q$-orthogonal complement. With the plus sign $Q$ is positive semidefinite; with the minus sign it has precisely one positive direction, at least one negative direction, and a possible nullspace.

For the plus sign, $U_0=\{Q>0\}$ is connected since rank $Q\ge2$. If $D\subsetneq U_0$, choose $u\in\partial D\cap U_0$ and $w\in D$ such that their span has $Q$ positive definite, possible by choosing their images independent modulo $\ker Q$. On their plane the nondegenerate conic has the elliptic support type, so the projection’s domain interior contains $u$, again impossible. Thus $D=U_0$, contrary to unboundedness because $U_0$ is symmetric in sign and $D$ is in an open halfspace.

For the minus sign, let $U_0$ be the timelike component containing $D$. The same argument applies: at a missing boundary point of $D$ inside $U_0$, choose a plane with another timelike vector of $D$ independent modulo the nullspace. The restricted discriminant has signature $(1,1)$, so the projection’s domain is the whole corresponding timelike component in that plane. This contradicts the boundary point; therefore $D=U_0$. Write $Q=t^2-\|x\|^2$ with additional null coordinates. The support inequalities on $D$ permit arbitrary null coordinates, so full-dimensionality forces their absence. Taking $t=1$ reconstructs $$s\le-\sup_{\|x\|<1}\bigl(x\cdot y+\sqrt{1-\|x\|^2}\bigr)
   =-\sqrt{1+\|y\|^2},$$ where the last equality is Cauchy–Schwarz. This is the convex side of one hyperboloid sheet. Adding $L$ back preserves the cone or solid convex quadric form, completing the proof.

# AI Usage

OpenAI Dot developed the support-function reduction, the linewise conic argument and the natural-domain proof, checked the original problem and related literature, and drafted the note. No computer certificate or formal proof language is used.

# AI Reviewers

An independent OpenAI reviewer checked the original scope, recession and lineality reduction, all projected support domains, algebraic interpolation and degree-preserving Bertini cuts, and the reconstruction in every discriminant case.





Poonen, Bjorn, and Kaloyan Slavov. 2022. “The Exceptional Locus in the Bertini Irreducibility Theorem for a Morphism.” *International Mathematics Research Notices*, no. 6: 4503–13. <https://doi.org/10.1093/imrn/rnaa182>.





Soltan, Valeriu. 2019. “Characteristic Properties of Ellipsoids and Convex Quadrics.” *Aequationes Mathematicae* 93: 371–413. <https://doi.org/10.1007/s00010-018-0620-1>.




