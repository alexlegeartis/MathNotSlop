# Realization of Lie Groups as Full Riemannian Isometry Groups (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every finite-dimensional second-countable Lie group occurs as the full isometry group of a connected smooth Riemannian manifold. A group of dimension $d$ admits such a realization in dimension $d+q$ whenever $q\ge3$ and $\binom q2\ge d$. We construct a connected principal bundle, encode its fiber tangent space in the normal connection, and mark a single fiber by a scalar-curvature maximum. The scalar-curvature Hessian and third derivative canonically determine its normal frame. These invariants force all point-fixing isometries to have identity differential, proving the general noncompact realization sought by Konstantis.

## Original question

[Panagiotis Konstantis, MathOverflow 87070 (30 January 2012)](https://mathoverflow.net/questions/87070/) asks:

> Suppose a finite-dimensional Lie group $G$ is given. Does there exist a connected manifold $M$ and a Riemannian metric $g$, such that $G$ is the full isometry group of $(M,g)$?

Here connectedness is imposed on $M$, not $G$. Compact and countable-discrete Lie groups are classical cases, credited below. [Petrunin's 2012 answer](https://mathoverflow.net/a/87087) suggests a generic invariant metric on $G\times\mathbb T^2$ and a holonomy argument; the required preservation of the orbit fibration is not established, and the product is disconnected for disconnected $G$. [Kohan's 2023 discussion](https://math.stackexchange.com/a/4663642) of a separate conformal question explicitly leaves the general noncompact Riemannian realization open.

## Theorem

Let $G$ be a second-countable Lie group of dimension $d$. For any integer $q\ge3$ with $\binom q2\ge d$, there is a connected smooth Riemannian manifold $(M,g)$ of dimension $d+q$ with $\operatorname{Isom}(M,g)\cong G$ as Lie groups.

The metric construction works on the connected total space of any smooth principal $G$-bundle of base dimension $q$.

### 1. Connected total space

Take $B=(\mathbb R^2\setminus\{(j,0):j=1,2,\ldots\})\times\mathbb R^{q-2}$. Its fundamental group is free on countably many loops around the punctures by finite-puncture exhaustion and van Kampen. Since $G^0$ is open and path connected, the quotient $G/G^0$ is countable. Choose representatives of a generating list and use freeness to obtain a homomorphism $\rho:\pi_1(B)\to G$ whose image projects onto $G/G^0$. Form

$$
P=(\widetilde B\times G)/\pi_1(B),\qquad
\gamma\cdot(\widetilde b,h)=(\gamma\widetilde b,h\rho(\gamma)^{-1}).
$$

This is a left action since $\rho$ is a homomorphism. It is free and properly discontinuous via its first factor. The smooth second-countable quotient is a principal bundle $\pi:P\to B$ with the commuting free left $G$-action $k\cdot[\widetilde b,h]=[\widetilde b,kh]$. Base paths lift to paths to a chosen fiber; loops there give right multiplication by $\rho(\pi_1(B))$ or its inverses. This reaches every component of the fiber, and each component is path connected. Thus $P$ is connected, even if $G$ has infinitely many components.

### 2. Injective normal connection

On a trivialization $G\times U$, $0\in U\subset\mathbb R^q$, choose a left-invariant coframe $\theta^i$ on $G$ with dual fields $E_i$. Choose linearly independent skew-symmetric $q\times q$ matrices $C_i$, $1\le i\le d$. With base coordinates $t=(t_1,\ldots,t_q)^{\mathsf T}$ put

$$
h=\sum_i(\theta^i)^2+
\left|dt+\sum_i C_i t\,\theta^i\right|^2. \tag{1}
$$

The forms constitute a coframe, so the metric is positive definite and invariant. At $t=0$ the tangent space to the fiber $O_0=G\times\{0\}$ is orthogonal to the orthonormal normal frame $N_a=\partial_{t_a}$. The normal connection $\nabla^\perp$ is the normal projection of the Levi-Civita connection. By the Koszul formula, since $[E_i,N_a]=[N_a,N_b]=0$ and $h(E_i,N_b)=(C_i t)_b$,

$$
2\langle\nabla^\perp_{E_i}N_a,N_b\rangle
=\partial_{t_a}(C_i t)_b-\partial_{t_b}(C_i t)_a
=2(C_i)_{ba}.
$$

Thus the normal-connection matrix depends injectively on the fiber tangent vector at $(e,0)$. At nearby $t$, the orthogonal projections of the $N_a$ onto the normal space of $O_t$ remain independent because the coordinate base directions complement the fiber tangents. Gram–Schmidt gives a smooth invariant orthonormal normal frame $\nu_a$. The map

$$
L_t(v)_{ba}=\langle\nabla^\perp_v\nu_a,\nu_b\rangle_h,
\qquad v\in T_{(e,t)}O_t, \tag{2}
$$

is continuous in $t$, hence injective for small $t$ by openness of full rank. This is automatic for $d=0$.

Any invariant orthonormal frame change on one fiber is a constant orthogonal matrix along that fiber, by transitivity of $G$. It conjugates (2), preserving injectivity. A conformal change $h'=e^{2u(t)}h$ leaves the normal spaces unchanged and gives new frame $\nu'_a=e^{-u}\nu_a$. For fiber-tangent $v$, the conformal connection formula reads

$$
\nabla'_v\nu'_a=e^{-u}(\nabla_v\nu_a+\nu_a(u)v).
$$

Normal projection removes the tangent term, so the matrix (2) in the new frame is the same. In particular its injection survives all base-dependent conformal changes of (1).

### 3. Globally bounded upper scalar curvature

Use a base partition of unity to extend (1) to an invariant smooth metric $g_0$, keeping it near zero. Its scalar curvature $R_0$ and the Laplacians of base-dependent functions descend to the base. Choose a countable locally finite compactly supported base partition of unity $\eta_j$ with $\eta_0=1$ near zero and pull it back to $P$. Set $a_0=1$ and choose $0<a_j\le1$ for $j\ge1$ small enough that

$$
a_j\le (1+\sup_{\pi^{-1}(\operatorname{supp}\eta_j)}|R_0|)^{-1/2},
\qquad
a_j\sup_P|\Delta_{g_0}\eta_j|\le2^{-j}.
$$

These suprema are finite because the functions descend to the base and the supports there are compact. Then $w=\sum_j a_j\eta_j$ is smooth, positive, at most one, and equals one near zero. Its Laplacian is uniformly bounded by summability and the compact base support of $\eta_0$. Outside $\operatorname{supp}\eta_0$ we have $w\le(1+|R_0|)^{-1/2}$ by the partition of unity, while $R_0$ is bounded on the preimage of that support. Thus $w^2 R_0$ is bounded above everywhere.

With $\bar g=w^{-2}g_0$, $n=d+q$, and the convention $\Delta=\operatorname{div}\operatorname{grad}$, the scalar conformal-change formula gives

$$
R_{\bar g}=w^2R_0+2(n-1)w\Delta_{g_0}w
 -n(n-1)|\operatorname{grad}_{g_0}w|^2.
$$

The first two terms are bounded above and the last is nonpositive, so $R_{\bar g}\le K$ globally. This metric still equals (1) near zero.

### 4. A distinguished fiber and its signed normal frame

Choose a compactly supported smooth $\phi$ on $\mathbb R^q$ such that $H=-\Delta\phi$ has a unique global maximum at zero, value one, simple negative Hessian eigenvalues, and nonzero cubic derivative along each unit Hessian eigenvector. Here is an explicit construction. Start with a radial nonnegative compactly supported smooth function equal to $1-|z|^2$ near zero and strictly less than one elsewhere. Subtract a radial nonnegative bump in a disjoint annulus to make its integral zero; call the result $H_0$. The radial solution of $-\Delta\phi_0=H_0$ is obtained from

$$
\phi'_0(r)=-r^{1-q}\int_0^r s^{q-1}H_0(s)\,ds,
$$

which vanishes beyond the support; choose the constant so that $\phi_0=0$ there. It is smooth at zero by its local radial polynomial expression. Add to $\phi_0$ the term

$$
\chi(z)\left(\sum_a \alpha_a z_a^4+\sum_a\beta_a z_a^5\right)
$$

with compactly supported $\chi=1$ near zero, small distinct $\alpha_a$ and small nonzero $\beta_a$. Near zero,

$$
H(z)=1-\sum_a(1+12\alpha_a)z_a^2-\sum_a20\beta_a z_a^3.
$$

The required derivatives follow. For sufficiently small coefficients the Hessian is uniformly negative definite on a small ball and the strict gap below one for $H_0$ on its complement persists, giving uniqueness of the maximum.

Fix $A>0$ with $R_{\bar g}(e,0)+2(n-1)A>K+2$. For small $s>0$ define $u_s(t)=As^2\phi(t/s)$ on the chart and zero outside; put $g_s=e^{2u_s}\bar g$. In rescaled coordinates $z=t/s$, let $F_s(z)=R_{g_s}(e,sz)$. On a fixed closed ball containing the support of $\phi$ in its interior,

$$
F_s\longrightarrow F=R_{\bar g}(e,0)+2(n-1)A H(z)
\quad\text{in }C^3. \tag{3}
$$

For verification, on base functions the Laplacian of $\bar g$ has form $a^{ab}(t)\partial_{ab}+b^a(t)\partial_a$ with smooth coefficients, summed indices and $a^{ab}(0)=\delta_{ab}$ by (1). Thus

$$
\Delta_{\bar g}u_s=Aa^{ab}(sz)\phi_{ab}(z)+As b^a(sz)\phi_a(z)
\longrightarrow A\Delta\phi
$$

in rescaled $C^3$, with squared gradient $O(s^2)$ in the same norm. The conformal formula

$$
R_{e^{2u}\bar g}
=e^{-2u}(R_{\bar g}-2(n-1)\Delta_{\bar g}u
 -(n-1)(n-2)|\nabla u|^2)
$$

then gives (3), since the background scalar curvature and the exponential factor converge to their values at zero in this norm.

Strict concavity of $F$ on a small ball and its uniform gap on the remaining rescaled ball imply, by $C^2$ convergence, that $F_s$ has a unique interior maximizer $z_s\to0$: the gap forces an interior maximum and the Hessian remains negative definite on the small ball. Its value exceeds $K+1$. Outside the rescaled ball the metric is unchanged and $R_{\bar g}\le K$. Thus the global maximizer set of $R=R_{g_s}$ is precisely one whole fiber $O=O_{t_s}$, $t_s=sz_s$.

At any point of $O$, $dR=0$ and the Hessian vanishes when one argument is tangent to the fiber because $R$ only depends on the base. At $(e,t_s)$ the orthonormal normal frame $e^{-u_s}\nu_a$ projects to base vectors tending to the coordinate axes. The normal Hessian matrix multiplied by $s^2$ converges to $D^2F(0)$ by (3), and there is no connection correction because $dR=0$. Hence the Hessian restricted to the normal space has simple negative eigenvalues for small $s$, and its unit eigenvectors tend up to signs to the coordinate axes. Similarly $s^3\nabla^3R$ on those normal frames tends to $D^3F(0)$. At a critical point the third covariant derivative differs from coordinate derivatives by Christoffel symbols multiplied by second derivatives, of order $O(s^{-2})$. The symbols stay bounded since the background is smooth and $u_s=O(s^2)$, $\partial_tu_s=O(s)$; the correction therefore vanishes after multiplication by $s^3$. Vertical derivatives of $R$ vanish. The diagonal cubics in $H$ show that the third covariant derivative along each unit normal Hessian eigenvector is nonzero. These conclusions hold along the whole fiber by invariance.

There is consequently a canonical orthonormal frame $n_a$ of the normal bundle along $O$: order the simple eigenvalues increasingly, and choose the sign of each unit eigenvector by $(\nabla^3R)(n_a,n_a,n_a)>0$. Simple eigenlines are smooth locally and the cubic convention patches the frame globally. Any isometry preserving $O$ preserves this frame field, and in particular the frame is $G$-invariant.

### 5. Rigidity

Choose $s$ sufficiently small for the preceding requirements and for injectivity of (2) at $t_s$. Write $g=g_s$ and $p=(e,t_s)$. By the two invariances above, the map

$$
\mathcal L_p(v)_{ba}=\langle\nabla^\perp_v n_a,n_b\rangle_g,
\qquad v\in T_pO
$$

is injective: the metric is a base-dependent conformal change of (1), and the signed frame and rescaled original frame are both invariant on the entire fiber.

Every isometry $I$ preserves $O$ as the unique global scalar-curvature maximizing fiber. Composing with an element of $G$ makes the resulting isometry $J$ fix $p$. It preserves the ordered signed normal eigenframe, so $D_pJ$ is the identity on the normal space. Since isometries preserve the normal connection of an invariant submanifold and $J$ preserves the entire frame field along $O$,

$$
\mathcal L_p(D_pJ\,v)=\mathcal L_p(v),\qquad v\in T_pO.
$$

Injectivity gives identity on the tangent space to the fiber as well. Hence $J$ is an isometry fixing $p$ with identity differential. The set where an isometry fixes a point and has identity differential is closed, and open by local normal exponential neighborhoods; by connectedness $J$ is the identity. Thus all isometries are elements of $G$.

The homomorphism $G\to\operatorname{Isom}(P,g)$ is a continuous bijection with continuous inverse by evaluation at $p$ and the principal orbit homeomorphism $G\to O$. The Myers–Steenrod theorem and smoothness of continuous homomorphisms of Lie groups identify it as a Lie group isomorphism. $\square$

## Related work and scope

- [Saerens–Zame (1987)](https://doi.org/10.1090/S0002-9947-1987-0879582-X), Theorem 1, proves the compact realization; §1 also discusses curvature methods for distinguishing orbits. [Bedford–Dadok (1987)](https://www.e-periodica.ch/cntmng?pid=com-001:1987:62::30), Theorem 3, gives related compact-group realizations by perturbing spheres.
- The dimension-zero case is classical: [Winkelmann (2001)](https://doi.org/10.4171/DM/108), [Allcock (2006)](https://doi.org/10.1090/S0002-9939-06-08460-7), and [Frigerio–Martelli (2006)](https://arxiv.org/abs/math/0509311) realize arbitrary countable groups by complete hyperbolic manifolds; [Aougab–Patel–Vlamis (2021)](https://doi.org/10.1007/s00208-021-02164-z), Theorem 6.2, strengthens this to certain fixed infinite-genus surfaces.
- [Winkelmann (2004)](https://arxiv.org/abs/math/0204225v2) and [Kan (2007)](https://doi.org/10.4171/CMH/95) realize connected Lie groups as full holomorphic automorphism groups of Stein hyperbolic complex manifolds, not as full ordinary Riemannian isometry groups. [Niemiec (2012/2014)](https://arxiv.org/abs/1201.5675v2) gives general proper-metric realizations, without the Riemannian metric requirement.
- [Chirvasitu (2021)](https://arxiv.org/abs/2008.10072v2), Lemma 3.8, gives the prior scalar-curvature marking principle. His [2026 work](https://arxiv.org/abs/2611.10854v1), Theorem 0.1, strengthens the compact-group/compact-manifold generic rigidity theorem and repairs a gap in Claim 4.7; Lemma 1.4 clarifies the marking lemma. Theorem 1.9 studies the curvature rank of an Ehresmann connection, from bivectors on the base to the Lie algebra. The construction above instead uses the Levi-Civita normal connection along the marked fiber, from fiber tangent vectors to $\mathfrak{so}(q)$, and fixes its frame intrinsically by scalar jets.

The new scope is arbitrary positive-dimensional noncompact Lie groups, including disconnected groups. The result asserts existence but neither completeness, optimal dimension nor a genericity theorem. No new compact or discrete subcase or conformal-group realization is claimed.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the exact original question, each step of the metric construction, the elimination of all additional isometries, and the relevant prior work.
