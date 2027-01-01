# An alternative Larman-point counterexample (2023)

Note 470. Alexey Kravatskiy. Research led by OpenAI Dot. First published 22 December 2026; revised 1 January 2027.

## Abstract

We give a smooth, positively curved quartic convex body in $\mathbb R^4$ whose interior points are all Larman points, but which is neither an ellipsoid nor a body of revolution. Patton (24 November 2026) had established a stronger negative answer in every dimension $n\ge4$, and a separate earlier Lean proof used a nonsmooth body. Our direct classification of all mirrors of one section distinguishes a non-revolution point and an explicit noncentral revolution point. The dimension-four statements are checked in Lean.

Conjecture 2 of Alfonseca, Cordier, Jerónimo-Castro and Morales-Amaya [1, arXiv v1, p. 3] concerns the symmetries of sections of a convex body $K\subset\mathbb R^n$, $n\ge3$. A point $p\in\operatorname{int}K$ is a *Larman point* if each affine hyperplane section through $p$ is invariant under reflection in an $(n-2)$-dimensional affine plane within the section. It is a *revolution point* if the reflecting plane can always be chosen to contain $p$. We use the interior-point formulation of the [revised preprint, v2, Definitions 1--2, p. 3](https://arxiv.org/pdf/2307.09585v2#page=3) (2025); the earlier version allows $p\in\mathbb R^n$.

> Does the existence of a Larman point that is not a revolution point force $K$ to be an ellipsoid or a body of revolution?
>
> [Alfonseca, Cordier, Jerónimo-Castro and Morales-Amaya, Conjecture 2, p. 3 (2023), paraphrased](https://arxiv.org/pdf/2307.09585v1#page=3).

Patton [3, Theorem 1] refuted this conjecture for every $n\ge4$ with positively curved analytic bodies, even excluding affine-conjugate line-axis revolution. We describe an alternative in dimension four using a nonhomogeneous equation and a direct one-section calculation. No three-dimensional assertion is made.

**Theorem 1.** In $\mathbb R^4$, write $A=\operatorname{span}(e_1,e_2)$, $B=\operatorname{span}(e_3,e_4)$, $a=x_1^2+x_2^2$, $b=x_3^2+x_4^2$, and set

$$
F(x)=a+b+a^2,\qquad K=\{x:F(x)\le1\}.
$$

The centrally symmetric convex body $K$ has smooth, positively curved boundary. Every interior point is a Larman point. The point $p=(1,1,1,1)/8$ is not a revolution point, whereas $q=(1,0,0,0)/8$ is a noncentral revolution point. The body is neither an ellipsoid nor a body of revolution.

*Proof.* The two orthogonal planes supply independent reflection symmetries, while the additional quartic in the first plane excludes both an ellipsoid and a line-axis body of revolution. We first verify the regularity of the example and then show that a particular section through $p$ has only two mirrors.

The defining function $F$ is even and satisfies $F(x)\ge\|x\|^2$; thus $K$ is closed, bounded and centrally symmetric. We have $F(0)=0$, $F(p)=1/16+1/1024$, $F(q)=1/64+1/4096$, so all three are interior. To see strict convexity, for $0<\lambda<1$ set $\mu=1-\lambda$. Squared norms of each projection satisfy

$$
a(\lambda x+\mu y)=\lambda a(x)+\mu a(y)-\lambda\mu a(x-y),
$$

and the same formula holds for $b$. As squaring is increasing on $[0,\infty)$ and convex, $a(\lambda x+\mu y)^2\le\lambda a(x)^2+\mu a(y)^2$. Hence

$$
F(\lambda x+\mu y)\le\lambda F(x)+\mu F(y)-\lambda\mu\|x-y\|^2.
$$

For distinct $x,y\in K$ the last expression is strictly less than 1.

The boundary is exactly $F=1$: a point with $F<1$ is interior by continuity; at any point $x$ with $F=1$, increasing its radius slightly leaves $K$, since $F(rx)=r^2(a+b)+r^4a^2>1$ for $r>1$. The polynomial is smooth and $\nabla F=((2+4a)x_1,(2+4a)x_2,2x_3,2x_4)$, so

$$
\nabla F(x)\cdot x=2(a+b)+4a^2>0\qquad(F(x)=1).
$$

For an explicit local graph of the boundary, solve for a nonzero coordinate, retaining its sign. For example, at a point $x^0$ with $x_1^0\ne0$ the graph is given near that point by

$$
x_1=\operatorname{sgn}(x_1^0)\sqrt{\frac{\sqrt{5-4(x_3^2+x_4^2)}-1}{2}-x_2^2}.
$$

Indeed $a^2+a+b=1$ gives $2a+1=\sqrt{5-4b}$. At the selected point the inner square root has positive argument $(2a+1)^2$ and the outer argument is $(x_1^0)^2>0$. Conversely, the displayed equation with those positive radicands implies $a+a^2+b=1$ by squaring. If $x_3^0\ne0$, instead use $x_3=\operatorname{sgn}(x_3^0)\sqrt{1-a-a^2-x_4^2}$. Swapping the two coordinates within either plane covers $x_2^0\ne0$ or $x_4^0\ne0$. At least one coordinate is nonzero on the boundary, and these formulas are smooth on the corresponding open neighborhoods.

Let $N=\nabla F/\|\nabla F\|$ be the outward unit normal, well defined near any boundary point. For every vector $v$, differentiation along the line $x+tv$ gives

$$
D^2F(x)[v,v]=2\|v\|^2+4a\|P_Av\|^2+8\langle P_Ax,P_Av\rangle^2\ge2\|v\|^2.
$$

If $v$ is tangent, $\langle\nabla F(x),v\rangle=0$. Differentiating the quotient

$$
\langle N(x+tv),v\rangle=\frac{\langle\nabla F(x+tv),v\rangle}{\|\nabla F(x+tv)\|}
$$

at zero, the term from differentiating the denominator vanishes. The resulting second fundamental form for the outward convex sign convention is $D^2F(x)[v,v]/\|\nabla F(x)\|$, strictly positive for nonzero $v$. Thus every principal curvature is positive.

*Sectional symmetries.* Let $\Pi=\{x:\langle x,u\rangle=c\}$, $u\ne0$, be arbitrary. In $A$ choose a unit vector $n$ perpendicular to $u$, and in $B$ choose a unit vector $m$ perpendicular to $u$. Such directions exist because each plane has dimension two, even if the corresponding component of $u$ is zero. The maps $x\mapsto x-2\langle x,n\rangle n$ and $x\mapsto x-2\langle x,m\rangle m$ preserve both squared block norms, hence $F$, and they preserve $\Pi$. Their fixed sets in $\Pi$ are the two-dimensional affine planes cut out by $\langle x,n\rangle=0$ and $\langle x,m\rangle=0$. Both are orthogonal reflections within $\Pi$. Therefore every interior point is a Larman point. The reflection with normal $m\in B$ also fixes $q\in A$, proving that $q$ is a revolution point. These conclusions hold for every hyperplane direction, including one whose normal has a zero block component.

*The section through $p$.* Take

$$
\Pi=\{x_1+x_3=\varepsilon\},\qquad\varepsilon=1/4,\quad x=(s,y,\varepsilon-s,z).
$$

The squared metric speeds of these coordinates are $2,1,1$, and the section is $P(s,y,z)\le0$, where

$$
P(s,y,z)=s^2+y^2+(\varepsilon-s)^2+z^2+(s^2+y^2)^2-1.
$$

A plane reflection of $\Pi$ has the ambient expression $T(x)=x-2(\langle x,n\rangle-k)n$, where $n=(\alpha,\beta,-\alpha,\gamma)$ is a unit vector in the direction space of $\Pi$. Consequently

$$
2\alpha^2+\beta^2+\gamma^2=1.
$$

We show that if $T$ preserves the section, then its negative direction is $e_2$ or $e_4$, and its offset $k$ is zero.

On the boundary take $s=0,y=t,z=\pm\sqrt{W(t)}$, where

$$
W(t)=15/16-t^2-t^4>0\qquad(|t|<1/2).
$$

The images of both points have $P=0$. For clarity, this follows directly from preservation and continuity: each point is in the section, and increasing $|z|$ slightly while fixing $s,y$ leaves the section. If its image had $P<0$, nearby outside points would have inside images, a contradiction.

For these boundary points the transformed coordinates have the form

$$
s'=L_s+C_s z,\qquad y'=L_y+C_y z,\qquad z'=L_z+I z,
$$

where $L_s=A_s t+B_s$, $L_y=A_y t+B_y$, $L_z=A_z t+B_z$, and

$$
\begin{aligned}
 A_s&=-2\alpha\beta, & C_s&=-2\alpha\gamma,\quad A_y=1-2\beta^2,\\
 C_y&=-2\beta\gamma, & A_z&=-2\beta\gamma,\quad I=1-2\gamma^2,\\
 (B_s,B_y,B_z)&=2(\alpha/4+k)(\alpha,\beta,\gamma).
\end{aligned}
$$

Put $U=L_s^2+L_y^2$, $V=2(C_s L_s+C_y L_y)$, $M=C_s^2+C_y^2$. Then $s'^2+y'^2=U+Vz+Mz^2$. Averaging $P(s',y',z')=0$ over the two signs of $z$ and substituting $z^2=W(t)$ gives the polynomial identity

$$
\begin{aligned}0={}&U+MW+(\varepsilon-L_s)^2+C_s^2W+L_z^2+I^2W-1\\ &+(U+MW)^2+V^2W.\end{aligned}
$$

It holds on an open interval. The only possible term of degree eight is the leading term of $(U+MW)^2$, with coefficient $M^2$; all other terms have degree at most six. Hence $M=0$. If $\gamma\ne0$, this forces $\alpha=\beta=0$. If $\gamma=0$, the same polynomial reduces to one of degree at most four, with coefficient of $t^4$ equal to $(A_s^2+A_y^2)^2-1$. Thus $A_s^2+A_y^2=1$. Substituting $A_s=-2\alpha\beta$, $A_y=1-2\beta^2$ and $2\alpha^2+\beta^2=1$ gives $A_s^2+A_y^2=1-4\alpha^2\beta^2$. Hence $\alpha\beta=0$. The only possible negative directions are therefore the three coordinate directions in $(s,y,z)$.

If the negative direction is $z$, then $\gamma^2=1$, $z'=-z+2\gamma k$, with $s,y$ unchanged. At $s=y=0$, subtracting the boundary equations at $z=\sqrt{15/16}$ and $z=-\sqrt{15/16}$ gives $k=0$. For the negative direction $y$, $\beta^2=1$, $y'=-y+2\beta k$. At the same boundary points $s=y=0$, $z=\pm\sqrt{15/16}$, the change in $P$ is $(2\beta k)^2+(2\beta k)^4$, so again $k=0$.

Finally, if the negative direction is $s$, then $2\alpha^2=1$ and $s'=r-s$ with $r=2\alpha(\alpha/4+k)$; $y,z$ are unchanged. Take $y=0$, $|s|<1/2$, and $z^2=1-s^2-(\varepsilon-s)^2-s^4>0$. Preservation gives the polynomial identity

$$
(r-s)^2+(\varepsilon-r+s)^2+(r-s)^4=s^2+(\varepsilon-s)^2+s^4.
$$

The cubic coefficient is $-4r$ on the left and zero on the right, so $r=0$. Then the linear terms have opposite nonzero coefficients, impossible. This excludes the last direction. Both $y=0$ and $z=0$ really are mirrors, as sign changes in individual coordinates preserve $F$. Neither contains $p$, so $p$ is not a revolution point.

*The global exclusions.* A bounded nonempty set cannot have two distinct centers: composing the two central reflections would give a nonzero translation preserving the set, whose iterates would escape every bounded set.

Suppose $K$ is a body of revolution about a line with unit direction $u$. Its section by $u^\perp$ is a ball centered at the intersection $r$ of the axis with $u^\perp$. It contains $0$ in its relative interior and is centrally symmetric about $0$, so $r=0$ by uniqueness of the center. Choose unit directions $n\in A\cap u^\perp$ and $m\in B\cap u^\perp$ as before. Both lie on the unit sphere of $u^\perp$; however $F(n)=2$ and $F(m)=1$. The section cannot be a ball centered at zero, a contradiction.

If $K$ is an ellipsoid, its center must be zero and it has the form $K=\{x:Q(x)\le1\}$ for a positive definite quadratic form $Q$. The points $\sqrt{2/3}\,e_1$ and $\sqrt{17/16}\,e_3$ lie outside $K$, since their respective $F$-values are $10/9$ and $17/16$. Homogeneity gives $Q(e_1)>3/2$ and $Q(e_3)>16/17$. But with $x=e_1/2$ and $y=\sqrt{11/16}\,e_3$, both $x+y$ and $x-y$ lie on $F=1$, so the parallelogram identity implies

$$
Q(x)+Q(y)=\frac{Q(x+y)+Q(x-y)}2\le1.
$$

The lower bounds give $Q(x)+Q(y)>3/8+11/17=139/136>1$, contradiction. This proves both exclusions. □

## Relation to the original questions

The two perpendicular reflecting normals in every section give, by composition, a half-turn about their common line of fixed points in $\Pi$. Explicitly the intersection with the two fixed planes has direction perpendicular to $u,n,m$; those directions are independent, and the composition fixes the line and acts by minus the identity on its two-dimensional perpendicular complement inside the section. The example therefore refutes both H(i) and H(ii) as formulated for all hyperplane sections on pp. 2--3 of [1, arXiv v1, Definition 3, pp. 5--6]; it makes no claim about H(iii), which asks for sections that are themselves bodies of revolution. Patton's construction also has the two independent block mirrors in four dimensions, hence these companion counterexamples follow from his earlier work.

The noncentral revolution point $q$ contradicts the literal higher-dimensional Theorem 1 of [the revised preprint, p. 3](https://arxiv.org/pdf/2307.09585v2#page=3). Its proof on [p. 15](https://arxiv.org/pdf/2307.09585v2#page=15) uses the assertion that if a reflecting plane $M$ is not perpendicular to a line $L$ through the marked point, its reflection changes $L\cap K$. When $L\subset M$, reflection instead fixes $L$ pointwise. Here let $L=q+\mathbb R e_2$, $\Gamma=\{x_1=1/8\}$ and $M=\Gamma\cap\{x_3=0\}$. Reflection in $M$ within $\Gamma$ is sign change in $x_3$, preserves the section and fixes $L$ pointwise, although $L$ is not perpendicular to $M$. The corresponding Theorem 2 of [1, arXiv v1, p. 4] is restricted to dimension three; we do not contradict that statement. The published journal abstract [1] also states the $n$-dimensional conclusion. The numbered proof locators given here refer to the revised preprint.

## Related work and scope

Patton's 24 November 2026 preprint [3, Theorem 1] uses homogeneous block quartics, with real-analytic boundaries and positive principal curvatures for every $n\ge4$. His criterion for noncentral points admitting a mirror through them in every section (Section 4) also gives the counterexample to the literal revised Theorem 1. Thus the counterexamples to the conjecture and the revised theorem both precede this note. Our proof uses a different nonhomogeneous equation and elementary boundary coefficient comparisons. Morales-Amaya [2, Theorem 1, p. 3] additionally prescribes the sectional reflecting planes parallel to one fixed hyperplane, with a condition on the marked point and the global planes of symmetry. That theorem is not refuted by this note. Neither the alternative here nor Patton's construction addresses the three-dimensional case.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9a0a84e1bd8e0c88ddd5b297ae41fcc04644ccc5/results/geometry/larman-point-conjecture-counterexample/lean) verifies the dimension-four construction in actual Euclidean space, strict convexity, the full boundary charts and positive tangent normal derivative, all sectional mirror symmetries and the half-turn, the two witnesses, the complete mirror classification of the chosen section, and both shape exclusions. It also checks the stated counterexample to the implication in the revised proof. All 21 modules were independently replayed successfully; the 45 main axiom reports use standard Lean axioms only, with no external theorem premises.

Patton [3, Formal Verification] reports two earlier Lean 4.19 formalizations of his existence assertions, with boundary regularity and symmetry classifications established in his written proofs; these formalizations were not independently replayed here. An earlier separate [Left to Solve proof by @survexman](https://github.com/lefttosolve2/open-math-agents/pull/87832), merged on 29 November 2026 and [credited on 6 December](https://lefttosolve.com/p/arxiv-2307.09585), uses the unit disc times a parallelogram rather than a smooth strictly convex body. The earlier [Lean declaration `OMA.disproof`](https://github.com/lefttosolve2/open-math-agents/blob/f9507b434826a81fb4a27336cbe30d794588210f/proofs/arxiv-2307.09585.lean#L347) instantiates the conjecture in dimension four. We inspected that code but did not replay it. We claim neither the first counterexample nor the first formal proof.

## AI Usage

OpenAI Dot developed the alternative boundary comparison, checked the sources, and prepared the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, earlier results and formal correspondence, and independently replayed Lean. This is AI verification, not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/3e8b289dde102401f583b7695494e1e774edcb76/results/geometry/larman-point-conjecture-counterexample/note.pdf) used multivariate polynomial division and an ambient symmetry-group argument. The revised proof uses a one-parameter boundary-average coefficient comparison and direct shape exclusions, matching the Lean formalization. The construction and conclusions are unchanged, and the earlier formalization is credited.

## References

[1] M. Angeles Alfonseca, M. Cordier, J. Jerónimo-Castro, and E. Morales-Amaya. Characterization of the sphere and of bodies of revolution by means of Larman points. *Advances in Geometry*, 24(2):247–262, 2024. [doi:10.1515/advgeom-2024-0007](https://doi.org/10.1515/advgeom-2024-0007) · [arXiv:2307.09585v1](https://arxiv.org/abs/2307.09585v1)

[2] E. Morales-Amaya. Convex bodies with sections with hyperplanes of symmetry, 2025. [arXiv:2509.17326v1](https://arxiv.org/abs/2509.17326v1)

[3] Luke Patton. Counterexamples to the Larman-point conjecture in dimensions at least four. Preprints.org, version 1, 2026. [doi:10.20944/preprints202611.2449.v1](https://doi.org/10.20944/preprints202611.2449.v1)
