# Three local modes of essential Toeplitz commutation (1997)

Note 1577. First published 26 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that bounded harmonic symbols with compact Bergman Toeplitz commutator can realize all three mutually exclusive local modes of Stroethoff's essential-commutation criterion on distinct nontrivial corona Gleason parts. In fact, the three parts can be chosen over any three distinct points of the unit circle, and both symbols are nonconstant on each part. This answers Stroethoff's 1997 question about variation of local behavior.

Let $D$ be the open unit disk with normalized planar area measure, and let $A^2(D)$ be its closed analytic subspace of $L^2(D)$. For a bounded symbol $u$, the Bergman Toeplitz operator is $T_u v=P(uv)$, where $P$ is the orthogonal projection onto $A^2(D)$. Write $M=M(H^\infty(D))$ for the maximal ideal space of the algebra of bounded analytic functions on $D$. Identify $D$ with its point evaluations in $M$; the corona is $M\setminus D$.

For bounded harmonic symbols $u,v$, Stroethoff [3, Theorem 1, p. 1081] proved that $[T_u,T_v]=T_uT_v-T_vT_u$ is compact if and only if on each Gleason part other than the disk at least one of the following holds: (1) both are analytic, (2) both are coanalytic, (3) a complex-linear combination with coefficients not both zero is constant. In [4, Theorem 4.10, p. 372 and the question on p. 373] he [asks whether the local behavior may differ on distinct parts](https://matwbn.icm.edu.pl/ksiazki/bcp/bcp38/bcp38122.pdf#page=13). We realize all three alternatives exclusively by localizing three singular analytic functions at separate boundary points.

**Theorem 1.** Fix distinct $\zeta_1,\zeta_2,\zeta_3\in\partial D$ and put

$$
 h_j(z)=\exp\left(-\frac{\zeta_j+z}{\zeta_j-z}\right),
$$

$$
 f=h_1+\overline{h_2}+h_3+\overline{h_3},\qquad
 g=h_1^2+\overline{h_2^2}+h_3+\overline{h_3}.
$$

Then $[T_f,T_g]$ is compact. Three distinct nontrivial corona Gleason parts admit exactly alternatives (1), (2), (3), respectively, with both restrictions nonconstant on each of them.

**Proof.** We first show that each singular function is constant on parts over the other boundary points, and then find a nontrivial part on which it is nonconstant.

## Localization and compactness

A point $m\in M$ is a unital complex multiplicative linear functional, with the pointwise topology on these functionals. Such functionals are automatically bounded: if $|u(z)|\le B$ in $D$ but $|m(u)|>B$, then $u-m(u)$ has a bounded analytic reciprocal, contradicting multiplicativity because $m(u-m(u))=0$. Thus this is the usual character space with its weak-star topology. Compactness follows by embedding the characters in the product of closed complex disks of radii $\|u\|_\infty$ indexed by $u\in H^\infty(D)$: unitality, complex linearity and multiplicativity are closed conditions. Carleson's corona theorem [1] states that the evaluations at points of $D$ are dense in $M$.

Write $Z(z)=z$. If $m(Z)=\lambda\in D$, then for every $u\in H^\infty(D)$ the quotient

$$
 q(z)=\frac{u(z)-u(\lambda)}{z-\lambda}
$$

belongs to $H^\infty(D)$ upon filling in the removable singularity: it is bounded near $\lambda$ and bounded away from that neighborhood by the supremum bound on $u$ divided by the distance to $\lambda$. Applying $m$ to $u-u(\lambda)=(Z-\lambda)q$ gives $m(u)=u(\lambda)$. Hence $|m(Z)|=1$ at every corona point.

The Gleason part $G(m)$ consists of points $n\in M$ with pseudohyperbolic distance from $m$ less than one; the distance is the supremum of $|n(u)|$ over $u\in H^\infty(D)$ with $\|u\|_\infty\le1$ and $m(u)=0$. Hoffman's canonical parametrization $L_m:D\to G(m)$ is onto, has $L_m(0)=m$, and makes $u\circ L_m$ analytic for every Gelfand transform of $u\in H^\infty(D)$ [2]; see also [3, p. 1081]. Here and below we use the same notation $u$ for its Gelfand transform and its disk values. A function on a part is called analytic (coanalytic) when its pullback by this parametrization is analytic (coanalytic); the property is independent of the chosen representative. For corona $m$, the analytic function $Z\circ L_m$ has modulus at most one by the character bound, and modulus one at zero. The maximum-modulus principle makes it constant. Thus every corona part lies entirely in one coordinate fiber

$$
 M_\xi=\{n\in M:n(Z)=\xi\},\qquad |\xi|=1.
$$

For $|\zeta|=1$ and $|z|<1$ we have

$$
\operatorname{Re}\frac{\zeta+z}{\zeta-z}
 =\frac{1-|z|^2}{|\zeta-z|^2}>0.
 \tag{1}
$$

Hence $h_\zeta(z)=\exp(-(\zeta+z)/(\zeta-z))$ is analytic and bounded by one on $D$, and extends holomorphically past every boundary point $\xi\ne\zeta$. It follows that its Gelfand transform equals the constant $h_\zeta(\xi)$ on $M_\xi$: a net of disk evaluations converging to $n\in M_\xi$ converges in both coordinate $Z$ and value $h_\zeta$, and the formula for $h_\zeta$ is continuous at $\xi$. This also applies to the square by multiplicativity.

The sums $f,g$ are bounded harmonic, and extend continuously to $M$ by the same sums of Gelfand transforms and conjugates. By fiber constancy, their restrictions modulo constants are $h_1,h_1^2$ on $M_{\zeta_1}$, $\overline{h_2},\overline{h_2^2}$ on $M_{\zeta_2}$, and $h_3+\overline{h_3}$ for both on $M_{\zeta_3}$. They are constant on every other fiber. Thus each corona part satisfies a local alternative in Stroethoff's characterization. The commutator is compact; this application uses the established criterion, not a new one.

## Three nontrivial local modes

It remains to show that each atom has a nonconstant pullback on some part in its own fiber. Fix $\zeta$ on the unit circle and put

$$
 u_\ell=\pi i\ell,\qquad z_\ell=\zeta\frac{u_\ell}{1+u_\ell}
 \quad(\ell=0,1,2,\ldots).
$$

Since $|1+u_\ell|^2=1+|u_\ell|^2$, these points lie in $D$ and approach $\zeta$. Directly,

$$
 \frac{\zeta+z_\ell}{\zeta-z_\ell}=1+2u_\ell,
 \qquad h_\zeta(z_\ell)=e^{-1}.
$$

Equation (1) gives $1-|z_\ell|^2=|\zeta-z_\ell|^2$. The derivative

$$
 h'_\zeta(z)=-\frac{2\zeta h_\zeta(z)}{(\zeta-z)^2}
$$

therefore satisfies

$$
(1-|z_\ell|^2)|h'_\zeta(z_\ell)|=2e^{-1}.
 \tag{2}
$$

Compactness of $M$ provides a cluster point $m$ of the evaluations, or equivalently convergence along a filter refining the tail filter. Continuity of $Z$ gives $m(Z)=\zeta$, so $m$ is a corona point. Define $H=h_\zeta\circ L_m$. For the disk automorphisms $\varphi_a(w)=(a-w)/(1-\overline a w)$,

$$
 \varphi_a(0)=a,\qquad |\varphi'_a(0)|=1-|a|^2.
$$

They map $D$ into itself since

$$
 |1-\overline a w|^2-|a-w|^2=(1-|a|^2)(1-|w|^2)>0.
$$

Stroethoff [3, Lemma 5, p. 1083] gives locally uniform convergence of $h_\zeta\circ\varphi_{z_\ell}$ along the convergent filter to $H$. Cauchy's derivative formula passes first derivatives to the limit. Taking values and derivative norms at zero, using (2), yields

$$
 H(0)=e^{-1},\qquad |H'(0)|=2e^{-1}.
$$

Thus $H$ is nonconstant; since $L_m$ is onto, $G(m)$ is nontrivial. Applying this construction at the three boundary points produces $m_1,m_2,m_3$ in distinct fibers and hence distinct nontrivial parts.

Write $H_j=h_j\circ L_{m_j}$. Both $H_j$ and $H_j^2$ have nonzero derivative at zero, as $H_j(0)=e^{-1}$. A function with nonzero complex derivative at zero cannot also have complex-differentiable conjugate there: differentiating in the real and imaginary directions gives opposite signs for the conjugate derivative, which would force the original derivative to vanish.

On the first part the pullbacks are $H_1+c$ and $H_1^2+d$ for constants $c,d$. Neither is coanalytic by the derivative obstruction. If $a(H_1+c)+b(H_1^2+d)=k$ is constant, then the quadratic polynomial $aX+bX^2$ is constant on the image of $H_1$. This image is infinite, since a finite connected subset of the complex plane is a singleton, whereas $H_1$ is continuous and nonconstant on the connected disk. Hence the polynomial itself is constant and $a=b=0$. The first part therefore exhibits only the analytic alternative, with both restrictions nonconstant. Conjugation of the same argument gives the exclusively coanalytic alternative on the second part.

On the third part the pullbacks are $H_3+\overline{H_3}+c$ and $H_3+\overline{H_3}+d$. Their difference is constant, but neither can be analytic, since subtracting the analytic terms would make $\overline{H_3}$ analytic, contradicting $H'_3(0)\ne0$. Conjugating yields the same contradiction for coanalyticity. Both are nonconstant, since constants are analytic and coanalytic. This establishes precisely the third alternative. Finally neither original disk symbol can be constant: by density and continuity its extension would be constant on every part, contradicting the nonconstant restrictions just proved. $\square$

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/65e71cda25a5e8c31409b166fb8c3c6359ccd0be/results/analysis-and-dynamical-systems/stroethoff-gleason-part-essential-commutation-modes/lean) constructs the actual bounded harmonic symbols, character space, normalized-area Bergman space, Toeplitz compression, and three distinct nontrivial parts with the stated exclusive behavior. It uses four established mathematical inputs: Carleson's density theorem [1]; Hoffman's parametrization and its locally uniform convergence property [2], [3, pp. 1081, 1083, Lemma 5]; closedness of the analytic Bergman subspace [3, p. 1080], [4, Example 1.6, p. 363]; and the compact-commutator criterion [3, Theorem 1], specialized to symbols that are sums of bounded analytic and conjugate-analytic functions. All localization, nonconstancy, exclusivity and compactness application steps are proved with these explicit inputs. The criterion and the other inputs are not re-proved in Lean. All twenty-one modules were independently replayed successfully; the 122 named axiom reports use only the standard axioms of Lean.

## AI Usage

OpenAI Dot developed the three singular-atom construction, expanded the analytic and operator arguments, and implemented the Lean proof.

## AI Reviewers

Separate OpenAI Dot review checked the source question, mathematical proof and exact formal scope, and independently replayed the frozen Lean sources.

## Revision history

The present version expands the character-space and operator constructions, derives the exact atom normalization, and proves polynomial independence using connectedness rather than open mapping. It records the formal proof and its inputs without changing the construction or claim of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/stroethoff-gleason-part-essential-commutation-modes/note.pdf).

## References

[1] Lennart Carleson. Interpolations by bounded analytic functions and the corona problem. *Annals of Mathematics*, 76(3):547–559, 1962.
[DOI 10.2307/1970375](https://doi.org/10.2307/1970375)

[2] Kenneth Hoffman. Bounded analytic functions and Gleason parts. *Annals of Mathematics*, 86(1):74–111, 1967.
[DOI 10.2307/1970361](https://doi.org/10.2307/1970361)

[3] Karel Stroethoff. Essentially commuting Toeplitz operators with harmonic symbols. *Canadian Journal of Mathematics*, 45(5):1080–1093, 1993.
[DOI 10.4153/CJM-1993-059-2](https://doi.org/10.4153/CJM-1993-059-2)

[4] Karel Stroethoff. The Berezin transform and operators on spaces of analytic functions. In *Banach Center Publications*, 38:361–380, 1997.
[DOI 10.4064/-38-1-361-380](https://doi.org/10.4064/-38-1-361-380)
