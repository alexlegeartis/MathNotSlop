# A singular stationary measure for folding maps on a circle (2015)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2111

Alexey Kravatskiy

Research led by OpenAI Dot

First published 28 December 2026; revised 2 January 2027

## Abstract

We prove that a four-direction folding process on a circle has a unique invariant probability that is singular continuous and has full support, disproving the conjecture of Burchard, Chambers and Dranovski (2015). The stationary currents separate, reducing the folding process to a half-circle quasi-invariance equation related to the earlier example of Conze and Guivarc'h (2000). We prove the folding realization for all nontrivial biases and irrational crease angles.

For a unit vector $w$ on $S^{d-1}$, let $R_wx=x-2(x\cdot w)w$, let $H_w=\{x:x\cdot w>0\}$, and define $F_wx=x$ on $H_w$, $F_wx=R_wx$ elsewhere. At each step a folding direction is drawn independently from a probability $\mu$. Suppose the open hemispheres for the support of $\mu$ cover the sphere (C1), and the corresponding reflections generate a dense subgroup of $O(d)$ (C2). Burchard, Chambers and Dranovski [1, Theorem 2 and Proposition 6.1, v1; Theorem 2, v2] proved that there is a unique regular Borel invariant probability $\rho$, with full support. They conjectured in [Conjecture 6.4 of v1, p. 17](https://arxiv.org/pdf/1509.02454v1#page=17), and asked again in [Question 7.3 of v2, p. 17](https://arxiv.org/pdf/1509.02454v2#page=17) [1], whether $\rho$ and uniform probability $\sigma$ have the same null sets.

## Theorem 1

Take $d=2$ and directions $u,v$ whose angle divided by $\pi$ is irrational. For $0<\lambda,p<1$ and $p\ne 1/2$, consider

$$
\mu=\lambda[p\delta_u+(1-p)\delta_{-u}]+\frac{1-\lambda}{2}(\delta_v+\delta_{-v}).
$$

The support satisfies (C1) and (C2), but the unique invariant probability is singular with respect to uniform probability and has no atoms. In particular it is singular continuous with full support.

## Proof

We use angular coordinates $C=\mathbb R/(2\pi\mathbb Z)$ on $S^1$. By rotating the coordinates, take the crease of the first pair to have angle zero; let $b$ be the angle of the second crease. Thus the normals to the creases point in the directions of angles $\pi/2$ and $b+\pi/2$. Write

$$
R_b x=2b-x,\qquad s_b(x)=\sin(x-b),\qquad H_b^\pm=\{x:\pm s_b(x)>0\}.
$$

The folds $F_b^\pm$ are identity on $H_b^\pm$ and $R_b$ elsewhere, including the crease where $R_bx=x$. Write $q=1-p$, $a=\lambda$, $r=1-\lambda$. The weights are $ap,aq,r/2,r/2$: one opposite pair is biased, the other balanced. Irrationality of $b/\pi$ makes the two creases disjoint, so the four open hemispheres cover the circle. The composition $T=R_bR_0$ translates by $2b$ and its integer powers are dense in the rotation group. Adding $R_0$ gives a dense subgroup of $O(2)$, checking (C1) and (C2). The source theorem applies. For explicit directions take $b=\pi(\sqrt2-1)$, $p=2/3$, and $\lambda=1/2$, giving the weights $1/3,1/6,1/4,1/4$.

### Separation of the currents.

For a finite measure $\nu$, put $P_{b,p,q}\nu=p(F_b^+)_\#\nu+q(F_b^-)_\#\nu$, where $p+q=1$. The stationarity condition is

$$
aP_{0,p,q}\rho+rP_{b,1/2,1/2}\rho=\rho.
$$

The identity for the uniform law in [1, proof of Proposition 7.1, v2 pp. 15–16] holds for every finite measure. The pair of images $(F_b^+x,F_b^-x)$ is either $(x,R_bx)$ or its reversal (also at the crease). Consequently

$$
(F_b^+)_\#\nu+(F_b^-)_\#\nu=\nu+(R_b)_\#\nu,
 \qquad R_bF_b^+=F_b^-,\quad R_bF_b^-=F_b^+.\tag{1}
$$

Let $J_{b,p,q}=P_{b,p,q}\rho-\rho$, a finite signed measure of total mass zero. The two identities in (1) imply $(R_b)_\#J_{b,p,q}=-J_{b,p,q}$. Indeed, $(I+(R_b)_\#)P_{b,p,q}\rho=(F_b^+)_\#\rho+(F_b^-)_\#\rho=\rho+(R_b)_\#\rho$, because $p+q=1$. Subtracting $(I+(R_b)_\#)\rho$ gives the antisymmetry. Set $J_0=J_{0,p,q}$, $J_b=J_{b,1/2,1/2}$. Stationarity gives $aJ_0+rJ_b=0$. Since $a,r>0$ and $J_b$ is antisymmetric under $R_b$, also $J_0$ is antisymmetric under $R_b$; it is already antisymmetric under $R_0$. Thus $T_\#J_0=J_0$.

For finite positive measures $\eta,\zeta$ of equal mass invariant under $T$, and continuous real $h$, the integral $I_\eta(x)=\int h(x+y)\,d\eta(y)$ is continuous by uniform continuity of $h$ on the compact circle. Invariance gives $I_\eta(x+2b)=I_\eta(x)$, so density of the rotation powers makes it constant. Likewise for $\zeta$. By Fubini the integral of $h(x+y)$ against their product equals both $\zeta(C)\int h\,d\eta$ and $\eta(C)\int h\,d\zeta$. Cancel their common mass if nonzero (otherwise both vanish). Continuous functions determine finite Borel measures, hence $\eta=\zeta$. The positive and negative parts of a signed translation-invariant measure are separately invariant by uniqueness of the Jordan decomposition, because translation is a measurable bijection preserving mutual singularity. For a current of total mass zero they have equal masses. Apply this to $J_0$; it vanishes and stationarity then implies $J_b=0$. Therefore

$$
P_{0,p,q}\rho=\rho,\qquad P_{b,1/2,1/2}\rho=\rho.\tag{2}
$$

The balanced identity in (1) also gives $(R_b)_\#\rho=\rho$. This is the folding-specific part of the proof: the mixture enforces each opposite pair's own equilibrium. The biased pair will now dictate a density or singleton-mass multiplier, while the balanced pair transports it by the irrational rotation.

### Singularity.

Let $m$ denote angular Haar measure on $C$, of total mass $2\pi$; its normalization is $\sigma=m/(2\pi)$. Let $f=d\rho_{\mathrm{ac}}/dm$ be the density of the absolutely continuous part of $\rho$. Choose a nonnegative measurable version finite everywhere by changing it to zero on a Haar-null exceptional set. We do not assume the singular part vanishes. Reflection preserves Haar and null sets, so the Radon–Nikodym derivative of $(R_0)_\#\rho$ with respect to $m$ is $f\circ R_0$. On $H_0^+$ the negative fold contributes no mass; by (1) and (2), restriction to this open semicircle gives

$$
\rho|_{H_0^+}=p[\rho+(R_0)_\#\rho]|_{H_0^+}.
$$

Analogously the restriction to $H_0^-$ has coefficient $q$. Taking Radon–Nikodym derivatives and using linearity gives $f(x)=p(f(x)+f(R_0x))$ almost everywhere on the positive semicircle, and $f(x)=q(f(x)+f(R_0x))$ on the negative one. The second identity in (2) gives $f(R_bx)=f(x)$ almost everywhere. Since the crease has Haar measure zero and reflection preserves Haar, with $c=p/q\ne1$ we obtain

$$
f(Tx)=c^{-1}f(x)\quad(s_0(x)>0),\qquad f(Tx)=cf(x)\quad(s_0(x)<0)\tag{3}
$$

almost everywhere. Both multipliers are positive. On $\{f>0\}$, put

$$
g_1(x)=\cos\frac{\pi\log f(x)}{\log c},\qquad
 g_2(x)=\sin\frac{\pi\log f(x)}{\log c};
$$

set both to zero when $f=0$. These are measurable. Multiplication of $f$ by either $c$ or $c^{-1}$ changes the argument by $\pi$ or $-\pi$, hence (3) gives $g_i(Tx)=-g_i(x)$ almost everywhere, including the zero set. Applying this identity twice is legitimate because $T$ preserves $m$. The translation $T^2$ is still irrational and therefore ergodic for Haar measure. Thus $g_i$ is constant almost everywhere; its anti-invariance under $T$ forces that constant to be zero. On the set where $f>0$, however, $g_1^2+g_2^2=1$. Consequently $f=0$ almost everywhere and $\rho\perp m$, equivalently $\rho\perp\sigma$. As $\rho$ and $\sigma$ are probabilities, mutual singularity provides a measurable set with zero $\rho$-mass and full $\sigma$-mass, disproving the conjectured equality of null sets.

### Absence of atoms.

The restriction equations used to obtain (3) also hold for singleton sets, with no density assumption. Write $M(x)=\rho(\{x\})$ and $k(x)=-1$ on $H_0^+$, $k(x)=+1$ on $H_0^-$, and $k(x)=0$ on the crease. On the positive semicircle the restriction equation gives $M(x)=p(M(x)+M(R_0x))$; on the negative one it has coefficient $q$. Thus (2) gives $M(R_bx)=M(x)$ and $M(R_0x)=c^{k(x)}M(x)$. The latter holds at the crease because the reflection fixes its points. Thus

$$
M(T^nx)=M(x)c^{\sum_{j=0}^{n-1}k(T^jx)}.\tag{4}
$$

The two open semicircles have equal Haar mass, so the integer-valued step function $k$ has mean zero. Along a full angular period its successive values are $0,-1,0,1,0$, with the zeros at the creases and at the repeated endpoint. Its total variation is four. Normalize the angle by $2\pi$. The Denjoy–Koksma inequality (see [3, Lemma 5.1, p. 472, equation (5.1.1)] and [2, Lemma 4, p. 16]) gives $|\sum_{j<n} k(T^j x)|\le4$ for every $x$ along the denominators of the regular continued fraction convergents of the irrational angle. These denominators tend to infinity. In particular, if $M(x)>0$, (4) makes infinitely many distinct orbit points have masses at least $M(x)\min_{-4\le j\le4}c^j>0$, contradicting finiteness of $\rho$. This excludes atoms everywhere, including creases, and establishes the claimed singular continuous probability.

If instead $p=1/2$, both pairs are balanced and (1) shows directly that uniform probability is stationary, hence is the unique invariant probability by the source theorem, as already implied by [1, Proposition 7.1, arXiv v2 pp. 15–16]. The directional asymmetry, not a failure of orbit density, accounts for singularity here.

∎

## Related work
Conze [2, Theorem 4, p. 17] proved ergodicity of the integer-valued skew product with increments $1$ and $-1$ on the two half-open semicircles for every irrational angle.

Conze and Guivarc'h [3, section 5.3, pp. 473–474], referring to Conze, studied the corresponding quasi-invariance equation with multiplier $2$ on one semicircle and $1/2$ on the other, and singular measures for every irrational angle. Indeed the proved restrictions and balanced-reflection identity give $\rho(TA)=\int_A c^{k(x)}\,d\rho(x)$ for Borel $A$: apply them on each semicircle and use the fixed-point identity on the crease. When $p=2/3$ this is the same multiplier up to interchanging semicircles; the endpoint conventions agree $\rho$-almost everywhere by non-atomicity. Conze and Guivarc'h already exclude atoms for quasi-invariant measures with bounded-variation, mean-zero log cocycle by the Denjoy–Koksma estimate [3, p. 470, Remark (4)]. Our contribution concerns the folding-specific realization of the cocycle and the split-current argument, not the classical quasi-invariance example. No historical priority claim is made. The circle example refutes the universal assertion; we assert neither a counterexample in every dimension nor an answer about convergence in Question 7.4.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/295010e3f85d312034cfccf95342a9de8f514dd3/results/probability-and-statistics/burchard-chambers-dranovski-singular-folding-invariant-measure/lean) uses the actual additive circle of angular period $2\pi$, its Haar measure, finite Borel measures and their pushforwards, signed measures and Radon–Nikodym derivatives. It verifies the open-hemisphere cover, density of rotation powers, stationary-current separation, density phase obstruction and atom-mass iteration. There are exactly two explicit classical theorem inputs.

- **FoldingExistence**: Burchard–Chambers–Dranovski [1, Theorem 2 and equation (3), v2 p. 4], specialized to the four-direction angular representation; it supplies existence, uniqueness and full support of the stationary probability. Under $x\mapsto(\cos x,\sin x)$, the normals, reflections and hemispheres are precisely those above. The four weights are positive and sum to one, directions distinct; the proved cover and dense rotation powers give (C1) and (C2).
- **DK**: the established Denjoy–Koksma inequality [3, Lemma 5.1, p. 472] and [2, Lemma 4, p. 16], specialized to the sign function above of mean zero and variation four, with exact zero values on both creases. Every starting point and $N$ admit an integer $n>N$ with absolute cocycle sum at most four, since the continued fraction denominators tend to infinity.

Neither input asserts singularity or absence of atoms. Conditional on these established results the Lean proof verifies the exact four-direction counterexample, mutual singularity to uniform probability, absence of atoms, the explicit example and the even-law uniform case (grade B). The ordinary skew-product prior is not an additional premise. The proof of singularity applies to the actual Radon–Nikodym derivative, not to an assumed absolutely continuous stationary law. All fourteen accepted modules independently replayed successfully; the 83 named audited declarations depend only on standard Lean axioms.

## AI Usage
OpenAI Dot developed the folding-specific separation of currents, the proof of singularity and non-atomicity, and the Lean formalization. The earlier cocycle and non-atomicity ingredients are credited above.

## AI Reviewers
A separate OpenAI Dot review reconstructed the matched proof, checked the exact source questions, the two established inputs and the earlier cocycle results, and independently replayed all accepted Lean modules. This is AI review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/burchard-chambers-dranovski-singular-folding-invariant-measure/note.pdf) used Fourier coefficients and a separately normalized stationary absolutely continuous component. The revision uses the Jordan decomposition and continuous-integral argument, then the actual density's sine and cosine phases. It replaces the coarse grid estimate by the precise Denjoy–Koksma input and expands the earlier source attribution. The four-direction construction and conclusion are unchanged.

## References

[1] Almut Burchard, Gregory R. Chambers, and Anne Dranovski. Ergodic properties of folding maps on spheres. *Discrete and Continuous Dynamical Systems*, 37(3):1183–1200, 2017.
[doi:10.3934/dcds.2017049](https://doi.org/10.3934/dcds.2017049) [arXiv:1509.02454v2](https://arxiv.org/abs/1509.02454v2)

[2] Jean-Pierre Conze. [Équirépartition et ergodicité de transformations cylindriques](https://www.numdam.org/item/PSMIR_1976___2_A2_0/). *Publications des séminaires de mathématiques et informatique de Rennes*, (2):1–21, 1976. Séminaire de probabilité I, exposé 2.

[3] Jean-Pierre Conze and Yves Guivarc'h. Marches en milieu aléatoire et mesures quasi-invariantes pour un système dynamique. *Colloquium Mathematicum*, 84/85(2):457–480, 2000.
[doi:10.4064/cm-84/85-2-457-480](https://doi.org/10.4064/cm-84/85-2-457-480)
