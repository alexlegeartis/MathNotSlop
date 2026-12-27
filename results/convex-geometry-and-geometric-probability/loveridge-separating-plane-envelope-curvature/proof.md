::: slopquestion
Let two disjoint compact convex bodies in three dimensions be given. Is the measure of their separating planes the total absolute mean curvature (or wedge function) of the separating double-support envelope, minus the corresponding curvature of both caps?
:::

# Statement and curvature convention

Let $A,B\subset\mathbb R^3$ be disjoint compact convex bodies with nonempty interior. Put $D=A-B$, $E=\operatorname{conv}(D\cup\{0\})$, and $$G=h_D=h_A+h_{-B},\qquad \Omega=\{u\in S^2:G(u)<0\},\qquad \Gamma=\{G=0\}.$$ Orient a separating plane once, from $A$ towards $B$. In the usual invariant plane normalization, its measure is $$\label{sep}
 m(A,B)=\int_\Omega -G(u)\,d\sigma(u),$$ because for a fixed direction $u$ the strictly separating signed offsets form the interval $(h_A(u),-h_B(-u))$. Weak separator endpoints have zero offset measure. Here $\sigma$ is spherical area, not probability.

Write $F_K(u)=\{x\in K:x\cdot u=h_K(u)\}$. Let $M_K$ be the normal-direction mean-curvature (first area) measure, normalized to push forward $H\,d\mathcal H^2$, $H=(\kappa_1+\kappa_2)/2$, by the Gauss map on a smooth convex surface. In the polyhedral case an edge of length $\ell$ contributes $\ell/2$ times the arc-length measure of its exterior normal arc. The strict normal caps have curvatures $M_A(\Omega)$ and $M_{-B}(\Omega)$.

The normal-indexed bridge at $u\in\Gamma$ is $$Z_u=\operatorname{conv}(F_A(u)\cup F_B(-u))\setminus(A\cup B).$$ Its mean-curvature measure, with the separating support planes as normal data, is $$\label{env}
 M_{\rm env}=\frac12\int_\Gamma \mathcal H^1(Z_u)\,d\mathcal H^1(u).$$ At almost every boundary normal this fiber is exactly one gap segment, as proved below. Formula the envelope identity is the normal-indexed extension of ordinary absolute mean curvature of the smooth ruled envelope and of the source's polyhedral wedge function; both identifications are established below. The thesis does not define an ordinary pointwise curvature for arbitrary singular envelopes, so the envelope identity makes that part of its formulation precise rather than asserting equality for some unrelated singular-curvature convention.

::: theorem
**Theorem 1**. *For every such pair $A,B$, $$\boxed{m(A,B)=M_{\rm env}-M_A(\Omega)-M_{-B}(\Omega).}$$ For smooth positive-curvature bodies, the envelope term is exactly the ordinary surface integral of absolute mean curvature over the separating double-tangent envelope. For polyhedra it is the separating wedge sum. For arbitrary compact convex bodies the identity holds in the explicit normal-indexed sense the envelope identity.*
:::

# The support-measure subtraction

The classical first area measure formula is $$\label{area}
 2 M_K=\Delta_{S^2}h_K+2h_K$$ in distributions [@schneider2014]. For positive support-radius matrix $Q_K=\nabla^2 h_K+h_KI$, its mean-curvature density in normal coordinates is $\operatorname{tr}Q_K/2$, which proves the formula in the smooth positive-curvature case. General bodies follow by smooth support-function approximation and weak continuity of mixed area measures. In particular $M$ is Minkowski linear and $M_K(S^2)=\int h_K\,d\sigma$.

Since $0\notin D$, strict separation gives $\bar u$ with $G(\bar u)<0$. Each $u$ with $G(u)=0$ is approached from $\Omega$ by normalizing $u+\varepsilon\bar u$; hence $\Gamma=\partial\Omega$. An interior ball in $D$ of radius $r>0$ centered at $z$ implies $G(u)\ge z\cdot u+r$, so $\{G\le0\}$ lies in a fixed open hemisphere. Its gnomonic image in that hemisphere is a compact convex planar set with nonempty interior, since support inequalities $x\cdot z'\le0$ for all $z'\in D$ are linear. Thus $\Gamma$ is a rectifiable simple curve admitting local bi-Lipschitz arc-length charts.

Now $h_E=\max(0,G)$. By the support-measure formula and the separating-plane integral, $$M_E(S^2)-M_D(S^2)=\int_{S^2}(\max(0,G)-G)\,d\sigma=m(A,B).$$ On the open set $\Omega$, $M_E=0$; on the open set $\{G>0\}$, $M_E=M_D$. Both statements follow from locality in the support-measure formula. Consequently $$\label{split}
 m(A,B)=M_E(\Gamma)-M_D(\Gamma)-M_A(\Omega)-M_{-B}(\Omega).$$

# A normal-fiber coarea identity

We prove the geometric identification, valid without a curvature-radius or strict-convexity hypothesis: $$\label{fiber}
 M_K(\Gamma)=\frac12\int_\Gamma\mathcal H^1(F_K(u))\,d\mathcal H^1(u).$$ Let $L=K+B_2^3$, with $B_2^3$ the unit ball. Its parallel boundary is a $C^{1,1}$ level of the distance from $K$, and the unit Gauss map $N(x)=x-P_K(x)$ is Lipschitz, where $P_K$ is nearest-point projection. Its principal curvatures are nonnegative a.e. Its normal mean-curvature measure is the push-forward of $H\,d\mathcal H^2$: indeed the outer-offset map $x\mapsto x+tN(x)$ is bijective onto the next parallel surface, preserves the normal, and has two-dimensional Jacobian $(1+t\kappa_1)(1+t\kappa_2)$, whose middle coefficient is $2H$. Comparison with the surface area measure polynomial gives this assertion. Minkowski linearity and the spherical-area formula for $M_{B_2^3}$ imply $M_L(\Gamma)=M_K(\Gamma)$.

On $N^{-1}(\Gamma)$ the two-dimensional Jacobian of $N$ vanishes a.e., by the area formula and $\mathcal H^2(\Gamma)=0$. Thus the rank is at most one, and nonnegativity gives $2H=J_1N$. The one-dimensional coarea formula yields $$2M_K(\Gamma)=\int_{N^{-1}(\Gamma)}J_1N\,d\mathcal H^2
 =\int_\Gamma\mathcal H^1(N^{-1}(u))\,d\mathcal H^1(u).$$ To see the last step with ordinary scalar coarea, partition $\Gamma$ into bi-Lipschitz arc-length charts $\gamma(s)$. The coordinate $s\circ N$ on a chart preimage extends Lipschitz to the surface. At density points of the preimage it has one-dimensional Jacobian equal to that of $N$, by differentiating $N=\gamma\circ(s\circ N)$ and using $|\gamma'|=1$. The preimage of exceptional null chart coordinates has zero coordinate derivative a.e. by scalar coarea, and then zero derivative of $N$ a.e. by its Lipschitz dependence on the coordinate on this preimage. Thus scalar coarea applies chart by chart [@federer1969]. The fiber $N^{-1}(u)=F_K(u)+u$ by the projection characterization of parallel surfaces, proving the normal-fiber formula.

At a.e. $u\in\Gamma$, let $\tau$ be its unit tangent. Every $z\in F_D(u)$ satisfies $z\cdot u=0$ and $z\cdot\tau=0$: along $\Gamma$, $z\cdot\gamma(s)\le h_D(\gamma(s))=0$, with equality at the given $s$, so differentiate at its maximum. Thus $F_D(u)$ is a compact segment on a line through $0$, contained in one ray because $0\notin D$. Moreover $$F_D(u)=F_A(u)-F_B(-u),\qquad F_E(u)=\operatorname{conv}(\{0\}\cup F_D(u)).$$ It follows that $F_A(u),F_B(-u)$ are disjoint intervals on a common affine line: fix a point in one interval and use the collinearity of all differences. If the nearest and furthest distances of $F_D(u)$ from $0$ are $\ell,L$, then their gap is $\ell>0$. Hence $$\mathcal H^1(F_E(u))-\mathcal H^1(F_D(u))
 =L-(L-\ell)=\ell=\mathcal H^1(Z_u).$$ Integrate using the normal-fiber formula for $E,D$ to obtain $M_E(\Gamma)-M_D(\Gamma)=M_{\rm env}$. Together with the boundary-measure subtraction this proves the theorem.

# Agreement with the classical envelope

For smooth positive-curvature bodies let $u(s)$ parametrize $\Gamma$ by arc length, $\tau=u'(s)$, and $a(u),b(u)$ denote the unique corresponding points of double support. On $\Gamma$, $\nabla_{S^2}G=a-b\ne0$, so $\Gamma$ is smooth. Put $d=b-a$. The actual ruled envelope used by Loveridge [@loveridge2002 Theorem 8.3.7] is $$X(s,t)=a(u(s))+t d(u(s)),\qquad 0<t<1.$$ We have $d\cdot u=d\cdot\tau=0$. The derivative of the positive-support parametrization gives $a_s=Q_A\tau$, $b_s=-Q_B\tau$ (at $-u$ for $B$), so $$p=X_s\cdot\tau=(1-t)\langle Q_A\tau,\tau\rangle-t\langle Q_B\tau,\tau\rangle .$$ It is strictly decreasing in $t$, with one zero. The exceptional parameter set has zero two-dimensional measure and so does its Lipschitz image. Elsewhere the tangent plane is $u^\perp$, its area factor is $|d||p|$, and a local unit normal is $u(s)$. The normal derivative along $X_t=d$ vanishes, and along $X_s$ equals $\tau$. The only nonzero principal curvature, up to sign, is $1/p$. Therefore $$|H|\,dA=\frac{|d|}{2}\,ds\,dt.$$ Integration in $t$ gives exactly the envelope identity. Countably many local immersed charts cover the regular surface; any intersections with distinct tangent planes have zero 2D area. At a common regular point with the same tangent plane the normal $u$ must coincide (the normal curve lies in an open hemisphere), so $s$ and then $t$ coincide, modulo the period. Thus no surface-area multiplicity is hidden. At the rank-drop curve the separating tangent plane agrees on both sides, so there is no additional separating wedge angle. The statement concerns normals of separating tangent planes, not a convention that introduces a jump of oriented normals between identical tangent planes.

For polyhedra, $\Gamma$ consists of finitely many normal arcs. On each open arc the normal rotates about the gap needle, with fixed endpoints and length $\ell$. Its contribution is $\ell/2$ times the normal angle, exactly the wedge function. Degenerate collinear contact edges pose no ambiguity: the source's Definition 3.2.1 requires an allowable needle to have no listed point in its interior, so the unique cross-body allowable needle on a common contact line is the nearest-endpoint gap. Longer joining segments contain a vertex in their interior. Moreover in Theorem 5.5.3 (pp. 85--87) the cap edge wedges are precisely those with positive separation function; zero separation bounds their caps and is double support. Thus the strict normal caps in our theorem match the original allocation, including partial normal arcs. Individual joining normals and planar facets contribute zero to the envelope curvature. Formula the envelope identity is an intrinsic normal-fiber extension of those ordinary meanings to arbitrary convex bodies, even when classical pointwise principal curvatures are not defined.

# Relation to the original partial results

Loveridge already proves the polyhedral statement (Theorem 5.5.3), the reduction of separating-plane measure to the Minkowski difference and a point (Theorem 8.3.2), and the corresponding ruled parametrizations (Theorem 8.3.7). His general curvature comparison is explicitly left unresolved in Chapter 8. The argument here completes that comparison by support-measure subtraction and normal-fiber coarea. His separate Conjecture 8.3.6 on addition of mean principal radii follows from the classical identity $Q_{A-B}=Q_A+Q_{-B}$ by taking traces wherever the radii exist; it is not asserted as a new independent result. The ordinary smooth positive-curvature result is literal; the arbitrary singular case uses the stated normal-indexed convention.

# AI Usage {#ai-usage .unnumbered}

The independent proof development, source crosswalk, and manuscript were carried out by OpenAI Dot (Astra research agent); a separate OpenAI Dot agent checked the current prior-work catalogues and original scope. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original conjecture, support-measure subtraction, normal-fiber coarea, the smooth ruled-envelope computation, and the explicit distinction between classical and generalized curvature. The primary polyhedral cap and gap-needle definitions were also checked by the research agent.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
