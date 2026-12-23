# Original question

A proper plane section meets both $\operatorname{int}K$ and $\partial K$. Soltan’s convex solid is closed, full-dimensional, and distinct from the entire space. A convex quadric is the boundary of a convex component of the complement of the zero set of a real quadratic polynomial.

> If all proper two-plane sections of $\partial K$ through $p$ are convex quadric curves, is it true that “either $\operatorname{bd}K$ is a convex quadric or $K$ is a convex cone with apex $p$”? *Soltan, [*Convex quadrics*, Problem 1, p. 95 (2010)](https://www.mathnet.ru/eng/basm273), paraphrased*

The point need not lie inside the solid, and the solid need not be bounded.



**Theorem 1**. *The answer is yes in every dimension $n\ge3$.*



Burton and Höbinger settled the compact case with arbitrary center, as recorded in (Soltan 2010, 2019). The interior-center case is also known. Soltan’s 2014 result (Soltan 2014), restated as Theorem 3.5 in (Soltan 2019), gives the full conclusion whenever at least one proper section through $p$ is not a hyperbola branch. The survey explicitly asks whether this extra assumption can be dropped. We handle the remaining case in which all proper sections are nondegenerate hyperbola branches.

# Conics in vertical planes



**Lemma 1**. *Let $U\subset\mathbb R^m$ be nonempty and open and $g:U\to\mathbb R$ continuous. Suppose that on each affine line, the graph over each local interval is contained in a nondegenerate conic in the vertical plane. Then the graph over some nonempty open subset of $U$ lies on a real quadratic hypersurface.*



#### First obtain a polynomial.

By induction on $m$, we first show that the graph satisfies a nonzero polynomial on an open patch; the case $m=1$ is immediate. Work in a product box $I\times V$ with coordinates $(t,z)$. Choose five distinct $t_i\in I$. Each $g_i(z)=g(t_i,z)$ inherits the line hypothesis. Apply induction successively to the five functions, shrinking to a nonempty open box of $z$ each time. This gives five nonzero polynomial relations $A_i(z,g_i(z))=0$. Over $\mathbb R(z)$, discard factors depending only on $z$ and take square-free parts in the last variable. After avoiding denominator, leading-coefficient and discriminant zeros, each $g_i$ is a continuous selection of a simple root, so is real analytic locally by the implicit function theorem. Their germs generate a finite extension $E/\mathbb R(z)$.

At each $z$, the points $(t_i,g_i(z))$ are distinct on a nondegenerate conic. They determine its equation up to scale by Bézout, so their $5\times6$ evaluation matrix for the monomials $t^2,tw,w^2,t,w,1$ has rank five. The signed maximal minors give a nonzero polynomial $R\in E[t,w]$ vanishing when $w=g(t,z)$. Its field norm for $E(t,w)/\mathbb R(z)(t,w)$ is a nonzero element $N\in\mathbb R(z)[t,w]$. In $E[t,w]$ the polynomial $N$ is divisible by $R$: use the characteristic equation of multiplication by $R$, whose constant term is the norm up to sign. This identity only requires evaluation of the actual anchor germs. Clearing and avoiding denominators yields the claimed nonzero polynomial relation.

#### The degree is two.

The graph patch is covered by the zero sets of the finitely many complex irreducible factors of an algebraizing polynomial, so one factor $P$ vanishes on an open graph patch. The projection of $X=\{P=0\}$ to $\mathbb C^m$ is dominant, since its image contains a real open base set. If $P$ and its complex conjugate were nonproportional, their common zero locus would have dimension at most $m-1$ and could not project onto that base set. Thus $P$ has a real normalization. It depends on $w$. Since $\partial P/\partial w$ has smaller $w$-degree and is nonzero, the common zero locus again has dimension at most $m-1$. Shrink the graph patch so that $\partial P/\partial w\ne0$ there.

While $m\ge2$, apply Bertini irreducibility to the projection $X\to\mathbb C^m\subset\mathbb P^m$: the inverse image of a general hyperplane is irreducible (Jouanolou 1983, Théorème 6.3(4)); see also (Poonen and Slavov 2022, Theorem 1.8), which allows nonconstant fiber dimension. We can choose a real affine hyperplane in the base meeting the open graph patch. Avoid also the directions $L$ for which the leading homogeneous part of $P$ vanishes identically on $L(u)=0$, since such linear forms must divide that fixed nonzero polynomial. This preserves the degree on restriction. The restricted polynomial is not a proper power: its $w$-derivative is nonzero at the retained graph points. Thus degree and complex irreducibility persist, and the projection on the new base is dominant. Iterating leaves a vertical plane over an affine line, with the original degree and a real conic arc. Bézout now forces degree two. This proves the lemma.

# Move the center to infinity

Translate $p$ to $0$ and suppose that $K$ is not a cone with apex $0$. On a halfspace $x_n>0$ use the projective coordinates $$(x',x_n)\longmapsto (u,w)=(x'/x_n,1/x_n).$$ The projective image of $p$ is the vertical point at infinity. Denote by $K'$ the image of $K$ in this chart; it is convex and relatively closed in $w>0$. Rays through $p$ are vertical fibers, and the portions of two-planes through $p$ become vertical planes.

If $p\notin K$, strict separation gives coordinates with $x_n\ge\eta>0$ on $K$. The upper endpoint of a vertical fiber of $K'$ is then finite, positive, and attained. The upper height is concave and continuous on the interior of the projection of $K'$.

If $p\in K$ and $K$ is not a cone, some ray from $0$ through an interior point has direction outside $\operatorname{rec}K$. Otherwise $\operatorname{int}K\subset\operatorname{rec}K$, and taking closures and using $0\in K$ gives equality. Choose $x_n$ positive along that ray. Over a small open neighborhood of its projected direction, the rays meet the interior of $K$ and are outside the closed recession cone. The lower endpoint in $K'$ is then finite, positive and attained. An endpoint limit at $w=0$ would give points arbitrarily far along a single ray of the closed convex set, making its direction recessional. The lower height is convex and continuous on this neighborhood.

In each case we have a continuous boundary graph over an open base and each fiber there meets the interior. For any affine line hitting the base, its vertical plane corresponds to a proper two-plane through $p$: it contains a graph endpoint and a point of the interior along that same fiber. By hypothesis the original section is a hyperbola branch. Its projective image lies on a nondegenerate conic, so the lemma applies. Pulling the resulting quadratic back projectively gives a nonzero quadratic $Q$ vanishing on an open patch of radial rays’ boundary endpoints.

# Propagation to the full solid

For any $x\in\partial K$, $x\ne p$, choose a point $y$ of the patch with $p,x,y$ not collinear. Their plane is proper, since the radial line through $y$ meets the interior. It contains an open arc of the patch: in the projective chart its vertical plane projects onto a line through an interior point of the open graph base. If the restriction of $Q$ to the plane is nonzero, it vanishes on an open arc of its nondegenerate hyperbola, hence is proportional to the conic equation. Whether it is zero identically or proportional, $Q(x)=0$. If $p\in\partial K$, the same holds at $p$ by continuity. Thus $\partial K\subset\{Q=0\}$.

For $x\in\operatorname{int}K$, at least one such anchored proper plane through $p,x$ has nonzero restriction of $Q$: their union contains the radial rays through an open set of base directions and hence contains a nonempty open set. If $x=p$, use any anchored proper plane for each ray. On the chosen plane $Q$ is proportional to the equation of the hyperbola section. Neither branch of the equation meets the interior of the solid branch, so $Q(x)\ne0$. Hence $\operatorname{int}K$ is connected and both open and closed relative to $\mathbb R^n\setminus\{Q=0\}$. It is a convex connected component, as desired.

# AI Usage

OpenAI Dot developed the projective reduction, the five-point algebraization and Bertini argument for the degree, and the propagation to the full solid. The proof uses standard Bertini irreducibility and Soltan’s prior nonhyperbolic theorem.

# AI Reviewers

An independent OpenAI reviewer checked the exact scope, anchor induction and norm, the real normalization and degree-preserving Bertini slices, and the projective and convex-solid arguments.





Jouanolou, Jean-Pierre. 1983. *Théorèmes de Bertini Et Applications*. Vol. 42. Progress in Mathematics. Birkhäuser.





Poonen, Bjorn, and Kaloyan Slavov. 2022. “The Exceptional Locus in the Bertini Irreducibility Theorem for a Morphism.” *International Mathematics Research Notices* 2022 (6): 4503–13. <https://doi.org/10.1093/imrn/rnaa182>.





Soltan, Valeriu. 2010. “Convex Quadrics.” *Buletinul Academiei de Ştiinţe a Republicii Moldova. Matematica*, no. 3(64): 94–106. <https://www.mathnet.ru/eng/basm273>.





———. 2014. “Characterizations of Convex Quadrics in Terms of Plane Quadric Sections, Midsurfaces, and Shadow-Boundaries.” In *New Frontiers of Multidisciplinary Research in STEAM-H*, edited by Bourama Toni, 90:79–110. Springer Proceedings in Mathematics & Statistics. Springer. <https://doi.org/10.1007/978-3-319-07755-0_4>.





———. 2019. “Characteristic Properties of Ellipsoids and Convex Quadrics.” *Aequationes Mathematicae* 93 (2): 371–413. <https://doi.org/10.1007/s00010-018-0620-1>.




