# Original conjecture

A point $p\in\operatorname{int}K$ is a *Larman point* if every affine hyperplane section through $p$ has a reflection symmetry in an $(n-2)$-plane. It is a *revolution point* if the reflecting plane can always be chosen to contain $p$. Conjecture 2 of Alfonseca, Cordier, Jerónimo-Castro and Morales-Amaya (María Angeles Alfonseca et al. 2023; M. Angeles Alfonseca et al. 2024) asks whether, for $n\ge3$, a Larman point that is not a revolution point forces one of two global shapes:

> Then either $K$ is an ellipsoid or $K$ is a body of revolution. *Alfonseca et al. (2023), Conjecture 2, p. 3. (María Angeles Alfonseca et al. 2023)*

This is the conclusion on page 3 of both arXiv versions; we use the interior-point formulation in version 2. A body of revolution here has Euclidean ball sections perpendicular to its axis, centered on the axis (María Angeles Alfonseca et al. 2023, Remark 2).



**Theorem 1**. *Let $A=\operatorname{span}(e_1,e_2)$ and $B=\operatorname{span}(e_3,e_4)$, and put $$a=x_1^2+x_2^2,\qquad b=x_3^2+x_4^2,\qquad
 K=\{x\in\mathbb R^4:\ a+b+a^2\le1\}.$$ The body $K$ is centrally symmetric, smooth and positively curved. Every interior point is a Larman point. The point $p=(1,1,1,1)/8$ is not a revolution point, whereas $q=(1,0,0,0)/8$ is a noncentral revolution point. The body $K$ is neither an ellipsoid nor a body of revolution.*



# Proof

Write $F=a+b+a^2$. The Hessian of $F$ is at least $2I$, since $a^2$ is convex. The level $F=1$ is compact and regular: for $x\ne0$, its radial derivative satisfies $x\cdot\nabla F(x)=2(a+b)+4a^2>0$. The second fundamental form on the tangent space is the restriction of $\nabla^2F/\|\nabla
F\|$, so the boundary has positive principal curvatures. Central symmetry is immediate. The points $p$ and $q$ are interior, as $F(p)=1/16+1/1024$ and $F(q)=1/64+1/4096$.

#### Symmetries in every section.

Let $\Pi$ be an arbitrary affine hyperplane, with direction $S$. Since $\dim S=3$, both $A\cap S$ and $B\cap S$ contain a nonzero vector. Take unit vectors $u_A,u_B$ in these intersections. The ambient reflections with these normals preserve $a$ and $b$, and, since their normals lie in $S$, restrict to plane reflections in $\Pi$. Thus every interior point is a Larman point. If $\Pi$ passes through $q$, the reflection normal to $u_B$ fixes $q$, giving a reflecting plane through it.

#### A section through $p$.

Take $\Pi=\{x_1+x_3=\varepsilon\}$ with $\varepsilon=1/4$. Its affine coordinates are $(s,y,z)=(x_1,x_2,x_4)$, with squared metric speeds $2,1,1$. The section is $P\le0$, where $$P(s,y,z)=z^2+(s^2+y^2)+(\varepsilon-s)^2+(s^2+y^2)^2-1 .$$ Let $T$ be a plane reflection of $\Pi$ preserving this section. Divide $P\circ T$ by $P=z^2+C(s,y)$ as polynomials in $z$. The remainder is $U(s,y)z+V(s,y)$. For every $(s,y)$ in the nonempty open set $C<0$, the two boundary points with $z=\pm\sqrt{-C}$ have images on the boundary. The remainder vanishes at both values, forcing $U$ and $V$ to vanish identically. Both polynomials have total degree four; hence $P\circ T=\gamma P$ with $\gamma\ne0$.

In the orthonormal coordinates $(\sqrt2s,y,z)$ the top term is $Q^2$, with $Q=(\sqrt2s)^2/2+y^2$. If $O$ is the orthogonal linear part of $T$, then $(Q\circ O)^2=\gamma Q^2$. Nonnegativity gives $Q\circ O=\sqrt\gamma Q$, and taking traces gives $\gamma=1$. The matrix of $Q$ has distinct eigenvalues $1/2,1,0$, so $O$ preserves each coordinate axis. Its unique negative eigendirection is therefore one coordinate axis. The affine reflection changes just that coordinate by $r\mapsto 2r_0-r$. For $r=s$ or $r=y$ the cubic coefficient in that variable is $-8r_0$ after reflection and zero before; for $r=z$ the linear coefficient similarly forces $r_0=0$. Negating $s$ changes the nonzero term $-2\varepsilon s$. Thus the only planes of symmetry are $y=0$ and $z=0$, neither containing $p$.

#### The global symmetry group.

All Euclidean symmetries fix the unique center $0$. The radius $t$ in direction $u$ on the unit sphere is determined by $$t^2+t^4\|P_Au\|^4=1 ,$$ where $P_A$ denotes orthogonal projection onto $A$. An orthogonal symmetry must preserve the quadratic form $\|P_Au\|^2$, and conversely $O(A)\times O(B)$ acts by symmetries. If $K$ were a body of revolution, all rotations fixing its axis would preserve this form. The axis would contain the center $0$. Those rotations are transitive on the unit sphere of the three-dimensional orthogonal complement of the axis. An invariant quadratic form is scalar on this complement and has zero mixed terms with the axis. But $\|P_Au\|^2$ has multiplicities $2+2$. Finally a centered ellipsoid invariant under $O(A)\times O(B)$ would have equation $c_Aa+c_Bb\le1$, with $c_A,c_B>0$. Its boundary cannot contain the curve $b=1-a-a^2$ for an interval of positive $a$ with $b>0$. This proves both exclusions.

# Related Work and Priority

Patton’s preprint of 24 November 2026 (Patton 2026, Theorem 1) already refutes the Larman-point conjecture in every dimension $n\ge4$ with positively curved analytic quartic bodies; it even excludes affine-conjugate line-axis revolution. His criterion for noncentral points with mirrors through them in every section also implies a counterexample to the literal higher-dimensional Theorem 1 in arXiv version 2. The present note does not claim either refutation as new. Its contribution is a different, nonhomogeneous equation $a+b+a^2\le1$ in four dimensions, a short explicit reflection classification in one section, and a concrete diagnosis of the reflection step in that revised preprint.

The two reflecting normals in a given $\Pi$ are perpendicular. Their composition is a half-turn about a line in $\Pi$. Thus the example also refutes the proposed alternatives H(i) and H(ii) for *all* hyperplane sections in dimension four (María Angeles Alfonseca et al. 2023, 2–3); it does not address H(iii), which asks for sections that are themselves bodies of revolution.

The point $q$ directly contradicts the literal statement of Theorem 1 in arXiv version 2, p. 3: that statement would make $K$ a body of revolution about $0q$. Its proof on p. 15 uses the implication that if a reflecting plane $M$ is not perpendicular to a line $L$ through the marked point, its reflection changes $L\cap K$. When $L\subset M$ the reflection instead fixes $L$ pointwise. Here one can take $L=q+\mathbb Re_2$, $\Gamma=\{x_1=1/8\}$ and $M=\Gamma\cap\{x_3=0\}$. The corresponding result in arXiv version 1 (Theorem 2, p. 4) was restricted to $\mathbb R^3$. The published abstract (M. Angeles Alfonseca et al. 2024) also states the $n$-dimensional conclusion; our theorem-number and proof references are to the revised preprint. Morales-Amaya’s later theorem (Morales-Amaya 2025) additionally prescribes sectional reflecting planes parallel to one fixed hyperplane, with a condition on global symmetry planes. It is not refuted by this note.

# AI Usage

OpenAI Dot developed the four-dimensional quartic construction, the reflection classification by polynomial division and comparison of homogeneous terms, and the symmetry-group argument excluding both global shapes. The proof uses no computer search or formal verification. A later literature check identified the earlier and broader result by Patton; the contribution and citation have been corrected accordingly.

# AI Reviewers

An independent OpenAI reviewer checked the source definitions and arXiv-version scope, all sectional symmetries, the polynomial identity and reflection classification, and both global shape exclusions.





Alfonseca, M. Angeles, Michelle Cordier, Jesús Jerónimo-Castro, and Efrén Morales-Amaya. 2024. “Characterization of the Sphere and of Bodies of Revolution by Means of Larman Points.” *Advances in Geometry* 24 (2): 247–62. <https://doi.org/10.1515/advgeom-2024-0007>.





Alfonseca, María Angeles, Michelle Cordier, Jesús Jerónimo-Castro, and Efrén Morales-Amaya. 2023. “A Characterization of the Sphere and a Body of Revolution by Means of Larman Points.” <https://arxiv.org/abs/2307.09585>.





Morales-Amaya, Efrén. 2025. “Convex Bodies with Sections with Hyperplanes of Symmetry.” <https://arxiv.org/abs/2509.17326>.





Patton, Luke. 2026. “Counterexamples to the Larman-Point Conjecture in Dimensions at Least Four.” Preprints.org, 24 November 2026. <https://www.preprints.org/manuscript/202611.2449>.




