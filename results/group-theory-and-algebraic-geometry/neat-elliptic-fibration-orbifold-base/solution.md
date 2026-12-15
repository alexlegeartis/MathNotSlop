# A neat elliptic fibration that is not a morphism to its orbifold base

## Abstract

A double fiber can acquire a component of multiplicity one after blowing up a point of the base and resolving the induced map. We construct a neat surjective morphism from a smooth projective threefold to a smooth projective surface with connected fibers, smooth elliptic general fiber and orbifold base of general type with simple normal crossings support. The morphism fails the orbifold multiplicity condition along a contracted divisor. This gives a counterexample to Theorem B of Bartsch [B, v1] and to its local differential assertion. No arithmetic or analytic consequence is being refuted.

## 1. The multiplicity condition

Work over the complex numbers. For a surjective morphism $f:X\to Y$ of smooth projective varieties and a prime divisor $D$ on $Y$, let $m_D$ be the minimum multiplicity among the components of $f^*D$ **dominating** $D$. Write
$$
 \Delta_f=\sum_D(1-1/m_D)D.
$$
By contrast, for $f$ to be a morphism to the C-pair $(Y,\Delta_f)$, **every** component of $f^*D$ must have multiplicity at least $m_D$. A morphism is neat if there is a proper birational morphism $p:X\to X_0$ to a smooth variety such that each prime divisor contracted by $f$ is contracted by $p$ [B, p. 3; BJR, Definition 2.1]. Contracted means that the image has codimension at least two.

Bartsch [B, Theorem A] already gives a counterexample without requiring neatness. The point here is to retain neatness, the additional hypothesis in [B, Theorem B].

**Theorem 1.** There is a neat surjective morphism $f:X\to Y$ of smooth projective varieties of dimensions three and two, with connected fibers and smooth elliptic general fiber, such that $\Delta_f$ has simple normal crossings support and $K_Y+\Delta_f$ is big, but $f:X\to(Y,\Delta_f)$ is not a C-pair morphism.

## 2. Construction and proof

Take a genus-two hyperelliptic curve $H$ with involution $\iota$, and an elliptic curve $J$ with a nonzero point $a$ of order two. On $J\times H$ the involution
$$
 (x,h)\longmapsto (x+a,\iota h)
$$
is free. The quotient $S$ is smooth projective and the quotient map is étale. The induced map $S\to H/\iota=\mathbf P^1$ has general fiber $J$ and six double fibers, one above each branch point. Indeed, away from the branch locus the two copies of $J$ are identified by translation. At a branch point the reduced fiber is $J/\langle a\rangle$, and the map in étale coordinates transverse to it is $u=z^2$.

Let $C$ be a smooth projective curve of genus two, and form
$$
 f_0:X_0=S\times C\longrightarrow Y_0=\mathbf P^1\times C.
$$
Let $D_1,\ldots,D_6$ be the six vertical branch curves on $Y_0$. Blow up a point $b\in D_1$ on the target, with exceptional curve $E$ and blowdown $\pi:Y\to Y_0$. In local coordinates at $b$ and along the reduced fiber the map is
$$
 (u,v)=(z^2,w);
$$
the elliptic coordinate is suppressed. Here $u=0$ defines $D_1$.

On the source first blow up the smooth reduced fiber $z=w=0$. The map to the target blowup requires the ratio $[z^2:w]$. In the chart $z=wc$ it becomes $[wc^2:1]$. In the chart $w=zt$ it becomes $[z:t]$. Blow up $z=t=0$ in the second chart. This is globally the intersection of the first exceptional divisor with the strict transform of the inverse image of the horizontal curve $\mathbf P^1\times\{\operatorname{pr}_2 b\}$. It is a smooth section over the first center. The ratio is now regular as a projective coordinate. Denote the resulting smooth projective variety by $X$, the composite blowdown by $p$, the strict transform of the first exceptional divisor by $A$, and the second exceptional divisor by $B$.

The induced morphism $f:X\to Y$ is surjective by properness and dominance. Its geometric generic fiber is connected, so all fibers are connected by Stein factorization and normality of $Y$. In the chart $z=tr$ of the second blowup, the map in target coordinates $(u/v,v)$ is simply
$$
 (u/v,v)=(r,t^2r).
$$
Here $A$ is $r=0$ and $B$ is $t=0$. Thus $A$ maps to a point, while $B$ dominates $E$. No other divisor is contracted: away from $b$ the original map has one-dimensional fibers, and the only divisors above $b$ are $A$ and $B$. Since $A$ is contracted by $p$ to the reduced fiber, $f$ is neat.

Let $\widetilde D_i$ denote the strict transforms and $F_1$ the strict transform of the reduced inverse image of $D_1$. The two charts give
$$
 f^*E=A+2B,\qquad f^*\widetilde D_1=A+2F_1.
$$
In each case only the component with coefficient two dominates the target divisor. The other five branch curves still have multiplicity two. Hence
$$
 \Delta_f=\tfrac12(E+\widetilde D_1+\cdots+\widetilde D_6)
$$
has simple normal crossings support, yet the coefficient one on $A$ violates both required inequalities. Finally
$$
 K_Y+\Delta_f=\pi^*\left(K_{Y_0}+\tfrac12\sum_i D_i\right)+E.
$$
The divisor in parentheses is ample: its two factors have degrees $-2+6/2=1$ and $2$, respectively. This proves the theorem. $\square$

## 3. Local versus global differentials

On the chart with $q=u/v$ the symmetric tensor $(dq)^{\otimes2}/q$ is a local orbifold differential for coefficient $1/2$ along $\widetilde D_1$. Its pullback is $(dr)^{\otimes2}/r$, which has a pole at the generic point of $A$. Thus the sheaf morphism of [B, Lemma 3.4] need not exist.

In that proof an auxiliary rational function clears poles outside the chosen open set and is a unit near the specified image point. It may introduce new poles **inside** the open set. Regularity over the noncontracted divisors for the original section does not establish the same regularity for its product with that function.

This distinction does not affect the global-section argument of [BJR, Lemma 2.5], where one starts with a global pluriform and no auxiliary function is needed. The example concerns [B, Theorem B] as formulated in version 1; it does not give counterexamples to the statements of Theorems C or D there.

## AI Usage

OpenAI Dot developed the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

[B] F. Bartsch, [The map to the orbifold base need not be an orbifold map](https://arxiv.org/pdf/2603.06083v1#page=3), arXiv:2603.06083v1, 6 March 2026, Theorem B and Lemmas 3.3–3.4.

[BJR] F. Bartsch, A. Javanpeykar and E. Rousseau, [The theorem of Maehara–Severi for maps of general type](https://eroussea.perso.math.cnrs.fr/severi_orbifold.pdf#page=6), Definition 2.1 and Lemma 2.5.
