# Pedal billiards characterize elliptical norms (2011)

Note 508. Alexey Kravatskiy. First published 22 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that a strictly convex, smooth normed plane has an elliptical unit disk if every nondegenerate triangle with three interior metric altitude feet admits a billiard orbit through those feet. This answers Question 2 of Lángi (2011; Question 1 in the revised preprint). The classical converse holds for triangles with all three feet interior; we give a direct proof matching the formalization.

Zsolt Lángi’s [Ellipsoid characterization theorems](https://arxiv.org/pdf/1105.3334v1#page=3) recalls the classical Fagnano orbit: the orthic (pedal) triangle of an acute Euclidean triangle is a billiard triangle. In a normed plane, metric altitude feet minimize distance from each vertex to the opposite side line; the pedal triangle joins them. Lángi asks whether the analogous billiard property for every triangle whose pedal triangle exists forces the norm’s unit disk to be an ellipse ([v1, Question 2, p. 4](https://arxiv.org/pdf/1105.3334v1#page=4); [v2, Question 1, p. 4](https://arxiv.org/pdf/1105.3334v2#page=4)). We need only test nondegenerate triangles with all three feet in the open sides, so our forward implication suffices for the original question.

**Theorem.** Let $F$ be a strictly convex, smooth norm on $\mathbb R^2$. The unit disk $\{x:F(x)\le1\}$ is an ellipse if and only if, for every nondegenerate triangle with all three metric altitude feet in the open sides, the pedal triangle satisfies the normed billiard law at every foot.

## The metric and its normal projections

Let $F$ be the norm on $V=\mathbb R^2$, and use a fixed Euclidean coordinate pairing $\langle\cdot,\cdot\rangle$ to represent covectors. For each nonzero $x$, smoothness means there is a unique supporting covector $g(x)$ normalized by
$$
  \langle g(x),x\rangle=F(x),\qquad \langle g(x),y\rangle\le F(y)\quad(y\in V).
$$
Put $g(0)=0$ for the harmless algebraic convention. Central symmetry gives $|\langle g(x),y\rangle|\le F(y)$, and uniqueness gives $g(rx)=g(x)$ for $r>0$, $g(-x)=-g(x)$. If $F(x)=F(y)=1$ and $x\ne y$, then $\langle g(x),y\rangle<1$: equality would force the midpoint to have norm at least one, in conflict with strict convexity. Consequently equality $\langle g(x),y\rangle=F(y)$ for nonzero $x,y$ implies that $y$ is a positive multiple of $x$. In particular, if $g(x)=g(y)$ for nonzero points, they are on the same positive ray.

We record the regularity needed for taking limits. Write $e_1,e_2$ for the fixed coordinate vectors and let $\|\cdot\|_\infty$ be the coordinate maximum norm. The triangle inequality and homogeneity give $F(x)\le (F(e_1)+F(e_2))\|x\|_\infty$, hence $F$ is Lipschitz. Its minimum on $\|x\|_\infty=1$ is positive, so $M=\{F\le1\}$ is compact, convex, symmetric and contains zero in its interior. All $g(x)$ lie in the compact rectangle $[-F(e_1),F(e_1)]\times[-F(e_2),F(e_2)]$. If $x_j\to x\ne0$, any limit of a subsequence of $g(x_j)$ satisfies the displayed supporting equalities and inequalities at $x$, hence equals $g(x)$. Thus $g$ is continuous off zero.

From the support inequalities,
$$
 \langle g(x),h\rangle\le F(x+h)-F(x)\le\langle g(x+h),h\rangle .
$$
This proves differentiability off zero with derivative $g(x)$ and, for every $x,y$,
$$
 \langle g(x),y-x\rangle\le \langle g(y),y-x\rangle.                 \tag{1}
$$
In particular, Birkhoff orthogonality $x\perp_B d$, defined by $F(x)\le F(x+td)$ for every real $t$, is for $x\ne0$ equivalent to $\langle g(x),d\rangle=0$. The forward implication follows by the directional derivative at the minimum of $t\mapsto F(x+td)$, and the reverse by the supporting inequality; the zero vector is orthogonal to every direction.

For $d\ne0$, let $n(d)$ maximize $\det(d,z)$ on $M$. The maximum is positive (use the normalized vector perpendicular to $d$ in the fixed coordinates), so $F(n(d))=1$. Strict convexity gives uniqueness. The Euclidean covector $z\mapsto\det(d,z)/\det(d,n(d))$ supports at $n(d)$, and annihilates $d$. Uniqueness of the maximum and compactness imply $n(d)$ varies continuously for $d\ne0$: a limit of maximizing points for $d_j\to d$ maximizes for $d$.

Every vector $x$ orthogonal to $d$ is a real multiple of $n(d)$. Indeed, if $x\ne0$, the covectors $g(x),g(n(d))$ both annihilate $d$ and are nonzero, hence proportional; their dual norms are one by the support inequalities and equality at the respective normalized points. The factor of proportionality is therefore $1$ or $-1$, and the strict support property gives the asserted ray. Define the projection scalar
$$
 P(x,d)=\frac{\det(x,n(d))}{\det(d,n(d))}.
$$
It is continuous in $(x,d)$ for $d\ne0$, linear in $x$, and $P(d,d)=1$. The residual $x-P(x,d)d$ is a multiple of $n(d)$, so its covector annihilates $d$ (using the zero convention). Conversely this annihilation for $x-td$ forces $t=P(x,d)$. Thus the metric foot from $x$ to a line through $a$ of direction $d$ is $a+P(x-a,d)d$. The support inequality also shows it minimizes the distance to the line; conversely a minimizer has a residual orthogonal to $d$, so it is unique. For $r\ne0$, changing the direction to $rd$ changes the scalar by a factor $1/r$.

For a nondegenerate triangle $A=0,B=b,C=c$, write its metric feet
$$
\begin{aligned}
 H_A&=b+\tau(c-b), & H_B&=\mu c, & H_C&=\nu b,\\
 \tau&=P(-b,c-b), &\mu&=P(b,c), &\nu&=P(c,b).
\end{aligned}
$$
We use the hypothesis only when $0<\tau,\mu,\nu<1$. Then the feet are distinct and in open sides. At each foot the other two are strictly on the inner side of its supporting edge: each is a strict convex combination of the opposite vertex and an endpoint of that edge. Thus the two rays are not separated by the line, as required in the source definition. For a foot $h$ with side direction $d$ and the other feet $r,s$, the source’s billiard law is that $t=0$ be a critical point of $t\mapsto F(r-h-td)+F(s-h-td)$, with the rays through $r,s$ on the same side of the line ([Lángi, v1 p. 2](https://arxiv.org/pdf/1105.3334v1#page=2)). Both differences at zero are nonzero. Their derivatives exist, so the same-side property just verified and differentiability give equivalence with
$$
 \langle g(r-h)+g(s-h),d\rangle=0.                                  \tag{2}
$$
Translation reduces an arbitrary triangle with vertices $a,b,c$ to $0,b-a,c-a$; it preserves every distance, foot residual, projection parameter, half-plane condition and derivative. Thus it suffices to check (2) in the translated coordinates.

Two elementary tests will be useful. If $d\ne0$ and $\langle g(x),d\rangle>0$, then $P(x,d)>0$. Otherwise $x-P(x,d)d$ is $x$ plus a nonnegative multiple of $d$, and its annihilation of $d$ contradicts (1). Likewise if $\langle g(b),c-b\rangle<0<\langle g(c),c-b\rangle$, then $0<\tau<1$: were the foot $b+\tau(c-b)$ on or before $b$, or on or after $c$, (1) would contradict its annihilation of $c-b$.

## The first limiting triangle: orthogonality becomes symmetric

Take unit vectors $u,v$ with $\langle g(u),v\rangle=0$; they are linearly independent since $g(u)(u)=1$. We show $\langle g(v),u\rangle=0$. Otherwise $\alpha=P(v,u)\ne0$. Since $P$ is linear in its first argument, change $v$ to $-v$ if necessary to make $\alpha>0$.

In fact $\alpha<1$. Put $z=v-\alpha u$, which is nonzero and orthogonal to $u$. Its supporting covector gives $F(z)=\langle g(z),v\rangle\le1$. Meanwhile $\langle g(-u),z\rangle=\alpha\le F(z)$. If $\alpha\ge1$, then $\alpha=F(z)=1$ and strict support forces $z=-u$, impossible since $u,v$ are independent.

Let $\eta_j=1/(j+2)$ and set $b_j=u+\eta_j v,\ c_j=v$. These triangles are nondegenerate and $P(b_j,v)=\eta_j$. The $C$-foot parameter tends to $\alpha\in(0,1)$. The limiting $A$-foot $h=H_A(u,v)$ has interior parameter because
$$
 \langle g(u),v-u\rangle=-1,\qquad
 \langle g(v),v-u\rangle=1-\langle g(v),u\rangle>0.
$$
By continuity all three feet are interior for all sufficiently large $j$. Their limits are $h,0,\alpha u$. Since $h$ is strictly between the independent vectors $u,v$, it is nonzero and not a multiple of $u$. Pass to the limit in (2) at the $B$-foot, whose side has direction $v$. The two limiting differences are nonzero, so continuity gives
$$
 \langle g(h),v\rangle+\langle g(\alpha u),v\rangle=0.
$$
The second term is zero. But a vector orthogonal to $v$ must lie on the line through $u$, a contradiction. This proves symmetric Birkhoff orthogonality for all unit pairs, hence for all nonzero pairs by homogeneity.

## The second limiting triangle: each coordinate reflection is an isometry

Again let $u,v$ be unit with $u\perp_B v$, so now $v\perp_B u$. The covectors $g(u),g(v)$ are the coordinate functionals in this basis. If $a>0$, then
$$
 \langle g(au+bv),u\rangle>0.                                      \tag{3}
$$
To see this, compare $bv$ and $au+bv$ in (1). Since the first covector annihilates $u$, the second pairing is nonnegative. If it were zero, the vector $au+bv$ would be a multiple of $v$, contrary to $a>0$. The analogous statement holds for $b>0$ and the $v$-component; signs for negative coefficients follow by oddness.

Let $w_j=\eta_j u+v$, and set $p_j=P(u,w_j)$. As $g(u)(w_j)=\eta_j>0$, the projection test gives $p_j>0$. Also $p_j\to P(u,v)=0$. The ratios $q_j=\eta_j/(\eta_j+p_j)$ belong to $(0,1)$; take one subsequence with $q_j\to q\in[0,1]$. This subsequence does not depend on the next parameter $\lambda>0$.

Consider $b=u,c=\lambda w_j$. Its feet near the apex are
$$
 H_B=p_jw_j,\qquad H_C=\lambda\eta_j u.
$$
Indeed $P(u,\lambda w_j)=p_j/\lambda$ and $P(\lambda w_j,u)=\lambda\eta_j$. Both feet are interior for all sufficiently large $j$. The limiting $A$-foot $h_\lambda=H_A(u,\lambda v)$ is interior because the endpoint pairings with $\lambda v-u$ are $-1$ and $\lambda$. This gives all three interior feet eventually, and
$$
 H_A\to h_\lambda,\qquad H_B,H_C\to0.
$$
In the $u,v$ coordinates both coefficients of $h_\lambda$ are positive. Denote the two positive components of $g(h_\lambda)$, justified by (3), by $\alpha_\lambda,\beta_\lambda$.

Divide $H_C-H_B$ by the positive scalar $\eta_j+p_j$. The resulting vector is
$$
 q_j(\lambda-p_j)u-(1-q_j)v\longrightarrow z_\lambda=q\lambda u-(1-q)v.
$$
The limit is nonzero, even for $q=0,1$, because $u,v$ are independent and $\lambda>0$. Since positive scaling does not change $g$, (2) at the $C$- and $B$-feet, respectively, gives on this common subsequence
$$
 \langle g(z_\lambda),u\rangle=\alpha_\lambda,\qquad
 \langle g(z_\lambda),v\rangle=-\beta_\lambda.                       \tag{4}
$$
For $\lambda=1$, $q=0$ would make the first component zero, and $q=1$ the second zero. Thus $0<q<1$.

Equation (4) pairs covectors by reflection in the first axis. To explain why it covers all directions, first let $x=au+bv$ with $a>0>b$. Choose $\lambda=a(1-q)/((-b)q)$; then $x$ is a positive multiple of $z_\lambda$. Consequently the covector with components $g(x)(u),-g(x)(v)$ is $g(h_\lambda)$. Next let $a,b>0$. By (3), $\lambda=g(x)(u)/g(x)(v)>0$. This makes $g(x)$ annihilate $\lambda v-u$. The same is true of $h_\lambda$, so the two are proportional by the normal-line property. Their positive coordinates make the factor positive. Now $g(x)=g(h_\lambda)$, and (4) provides the reflected covector $g(z_\lambda)$.

In either case there is a vector $y$ such that $g(y)(u)=g(x)(u)$ and $g(y)(v)=-g(x)(v)$. Supporting the point $x'=au-bv$ by $g(y)$ shows $F(x')\ge g(y)(x')=g(x)(x)=F(x)$. Applying the same argument to $x'$ gives equality. Central symmetry covers $a<0$, and the axes follow from homogeneity. We have proved
$$
 F(au+bv)=F(au-bv) \quad(a,b\in\mathbb R).                           \tag{5}
$$

## From axial symmetries to an ellipse

For any unit direction $v$, use $u=n(v)$. Both are unit and orthogonal in both orders. Since $g(u),g(v)$ are the coordinate functionals, (5) says that
$$
 R_v x=x-2\langle g(v),x\rangle v
$$
is an involutive linear norm isometry, fixing the $u$-axis and reversing the $v$-axis. In particular there is such an involution reversing any prescribed nonzero direction.

The involutions act transitively on the unit circle. For distinct unit $x,y$, take one reversing $d=x-y$; write $Rx=y+t d$. Since $R(x-y)=-d$, also $Ry=x+t d$. Both have norm one. The support at $y$ implies $t(\langle g(y),x\rangle-1)\le0$, so $t\ge0$ by strict support. The support at $x$ implies $t(1-\langle g(x),y\rangle)\le0$, so $t\le0$. Therefore $Rx=y$.

By the classical invariant extremal ellipsoid theorem of [Danzer, Laugwitz and Lenz (1957)](https://doi.org/10.1007/BF01899996), as stated and proved in [Güler and Gürtuna (2007), Lemma 4.3 and Theorem 4.5, pp. 13–14](https://arxiv.org/pdf/0709.0707v1#page=15), the compact convex body $M$ with nonempty interior has an ellipsoid invariant under all its affine automorphisms. Central symmetry forces its center to be zero. Thus a positive-definite quadratic form $Q$ is preserved by every $R_v$. By transitivity $Q$ has a constant positive value $k$ on $F=1$, hence by homogeneity $Q(x)=kF(x)^2$ for every $x$. Rescale $Q$ by $k$; the unit ball of $F$ is an ellipse.

## Converse

This is the classical Fagnano direction recalled in Lángi’s preprint; the following direct proof is confined to nondegenerate triangles with three open-side feet. For an elliptical norm, write $F(x)^2=B(x,x)$ for a positive-definite symmetric bilinear form. The support identity is $B(x,d)=F(x)\langle g(x),d\rangle$. Indeed, the absolute support bound gives
$$
 (F(x)+t\langle g(x),d\rangle)^2\le F(x+td)^2
   =F(x)^2+2tB(x,d)+t^2F(d)^2.
$$
Writing $\Delta=B(x,d)-F(x)\langle g(x),d\rangle$, it follows that $0\le2t\Delta+t^2F(d)^2$ for all real $t$. Taking $t=-\Delta/(F(d)^2+1)$ forces $\Delta=0$. Hence $\langle g(x),d\rangle=B(x,d)/F(x)$ whenever $x\ne0$. 

We check the billiard condition at any interior altitude foot $h$, with side endpoints $P,Q$ and opposite vertex $Z$. Translate $h$ to zero. Write $P=-u d,Q=v d,Z=z$, where $d=Q-P$, $u,v>0$, $u+v=1$, $B(z,d)=0$. The other two interior altitude feet are $R=(1-t)v d+t z$ and $S=-(1-w)u d+w z$, with $0<t,w<1$. Their metric-normal equations are
$$
 v(u+(1-t)v)B(d,d)=tB(z,z),\qquad
 u(v+(1-w)u)B(d,d)=wB(z,z).
$$
Eliminating $B(z,z)$ and canceling the positive factor $(u+v)B(d,d)$ yields $w(1-t)v=t(1-w)u$. Thus with $k=(1-t)v/t$, $R=t(z+kd)$ and $S=w(z-kd)$. The vectors $z+kd$ and $z-kd$ have equal norms, because $B(z,d)=0$, and opposite $B(\cdot,d)$-values. They are nonzero because the feet lie in distinct open sides. It follows that $g(R)(d)+g(S)(d)=0$. By the derivative equivalence (2), this is exactly the billiard law at $h$; the same reasoning applies at all three feet, with the two other feet on the inner side.

## Related work

[Glutsyuk and Matveev (2025)](https://doi.org/10.4213/sm10182e) give a Euclidean characterization under a projective reflection-law hypothesis. Their result does not concern the weaker test using only pedal triangles in a normed plane. We make no claim of historical firstness.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/7e0f0d0f90243e3f836f6b1fbfeae19066904304/results/geometry/langi-pedal-billiards/lean) verifies the actual norm, continuous supporting covectors, metric projections and unique feet, the same-side and critical-point reflection equivalence, the two limiting triangles, reflection isometries and transitive unit-circle action. It proves the full forward characterization for arbitrary triangle vertices, not just an anchored triangle (grade B), with one established theorem as an explicit parameter: the classical invariant extremal ellipsoid theorem of Danzer, Laugwitz and Lenz (1957), in Güler and Gürtuna (2007, Lemma 4.3 and Theorem 4.5, pp. 13–14). Its hypotheses are verified. The converse for interior feet is independently verified without external theorem parameters (grade A); it is classical and is not a separate new result. All 19 accepted modules independently replayed; all 172 named theorem audits used only standard Lean axioms.

## AI Usage

OpenAI Dot developed the limiting triangles, covector reflection argument and Lean proof.

## AI Reviewers

A separate OpenAI Dot review checked the original question, mathematical proof, established input and formal scope and independently replayed the accepted Lean sources.

## Revision history

The revision retains the two limiting triangles and replaces the final closure by an invariant-ellipsoid argument. It spells out projection, interiority and the reflection equivalence, uses a bounded ratio subsequence and adds the direct proof of the classical converse. The original forward scope is unchanged. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/langi-pedal-billiards/note.pdf) remains available.

## References

1. Zsolt Lángi. Ellipsoid characterization theorems. Advances in Geometry 13(1):145–154, 2013. [doi:10.1515/advgeom-2012-0031](https://doi.org/10.1515/advgeom-2012-0031), [arXiv:1105.3334v2](https://arxiv.org/abs/1105.3334v2)

2. Ludwig Danzer, Detlef Laugwitz and Hanfried Lenz. Über das Löwnersche Ellipsoid und sein Analogon unter den einem Eikörper einbeschriebenen Ellipsoiden. Archiv der Mathematik 8(3):214–219, 1957. [doi:10.1007/BF01899996](https://doi.org/10.1007/BF01899996)

3. Osman Güler and Filiz Gürtuna. The extremal volume ellipsoids of convex bodies, their symmetry properties, and their determination in some special cases. 2007. [arXiv:0709.0707v1](https://arxiv.org/abs/0709.0707v1)

4. Alexey A. Glutsyuk and Vladimir S. Matveev. If a Minkowski billiard is projective, then it is the standard billiard. Sbornik: Mathematics 216(5):638–653, 2025. [doi:10.4213/sm10182e](https://doi.org/10.4213/sm10182e)  [arXiv:2407.20159v1](https://arxiv.org/abs/2407.20159v1)
