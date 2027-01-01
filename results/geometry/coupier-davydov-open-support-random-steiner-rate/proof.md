# Quantitative random Steiner symmetrization under open-support laws (2012)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 28 December 2026; revised 1 January 2027.

**Abstract.** We prove an almost-sure Hausdorff rate for the open-support question of Coupier and Davydov (2012) on random Steiner symmetrization of convex bodies. For i.i.d. directions with support containing a nonempty open subset of the sphere, a uniform inertia-loss bound in terms of the small-ball masses on a cap gives a law-dependent rate, also for singular laws. A power lower bound on these masses gives a power rate with a logarithmic factor.

Coupier and Davydov [3, §6] ask about the speed of convergence for i.i.d. directions when the common law has support containing a nonempty open subset of the sphere:

> Is this condition sufficient to receive an assessment of the speed of convergence?

Coupier and Davydov [3, p. 619, second paragraph of §6]; see also [arXiv v1, p. 21](https://arxiv.org/pdf/1211.1785v1#page=21).

For convex bodies, the rate below depends on the distribution itself, without a density hypothesis.

**Theorem.** Let \(d\ge2\), let \(B\) be the closed unit ball of \(\mathbb R^d\), and let \(\kappa_d=|B|\), where \(|K|\) denotes Lebesgue volume and \(|x|\) the Euclidean norm. Let \(K_0\subset RB\), \(R\ge1\), be a convex body of volume \(\kappa_d\). Write \(K_n=S_{U_n}K_{n-1}\), where \(S_u\) denotes Steiner symmetrization across \(u^\perp\) and the \(U_n\) are i.i.d. directions of law \(\nu\) on \(S^{d-1}\). Suppose \(\operatorname{supp}\nu\) contains a nonempty open set. Choose a closed spherical cap \(C\) of angular radius \(0<\theta\le\pi/4\) within this set, and define
\[
q(s)=\inf_{u\in C}\nu\{v:|v-u|<s\},\qquad s>0.
\]
Then \(q(s)>0\) for every \(s>0\). There exist \(c,C_1>0\), depending only on \(d,R,\theta\), such that, with
\[
I(K)=\int_K |x|^2\,dx,\qquad E_n=I(K_n)-I(B),
\]
for \(n\ge1\), \(\varepsilon>0\),
\[
\mathbb P(E_n\ge\varepsilon)\le \frac{E_0}{nc\varepsilon^{3d}q(c\varepsilon)}.\tag{1}
\]
In particular, for
\[
N_j=\left\lceil\frac{(1+E_0)j^2 2^{3dj}}{c\,q(c2^{-j})}\right\rceil,\qquad j\ge1,
\]
almost surely, for all sufficiently large \(j\) and every \(n\ge N_j\),
\[
d_H(K_n,B)\le C_1 2^{-j/(2d)}.\tag{2}
\]
If additionally \(q(s)\ge a s^\beta\) for all sufficiently small \(s>0\), where \(a>0\), \(\beta\ge0\), then almost surely
\[
d_H(K_n,B)=O\left(\left(\frac{\log^2(n+2)}{n}\right)^{1/[2d(3d+\beta)]}\right).\tag{3}
\]
The implicit constant in (3) may be chosen deterministic; the eventual index is random. Other positive volumes reduce to this normalization by dilation.

*Proof.* The centered-fiber definition of Steiner symmetrization [3, Definition 2.1 and Lemma 2.1] shows it preserves the volume of a convex body and its containment in \(RB\): each centered interval has the length of the initial fiber and fits in the corresponding centered interval of \(RB\). The resulting compact convex body has nonempty interior by its positive volume. We use joint continuity of \((u,K)\mapsto S_uK\) on full-dimensional bodies [7, p. 343, after Lemma 2.2]. Thus the finite-prefix iterates are measurable. No direction density is needed.

### Uniform volume and inertia estimates

For two bodies \(K,L\) of this normalized class let \(s=d_H(K,L)>0\). Both are contained in \(RB\), so \(s\le 2R\). After exchanging \(K,L\) if necessary, take \(x\in K\) at distance greater than \(s/2\) from \(L\). Such a point exists by the definition of Hausdorff distance. With \(t=s/(8R)\), the set \((1-t)x+tK\) lies in \(K\) by convexity, and each of its points lies within \(2Rt=s/4\) of \(x\). It is disjoint from \(L\). The homothety has volume \(\kappa_dt^d\). Consequently, also for \(s=0\),
\[
|K\triangle L|\ge c_v d_H(K,L)^d,\qquad c_v=\frac{\kappa_d}{(8R)^d}.\tag{4}
\]
This volume comparison does not require that the origin belong to either body.

For \(L=B\), put \(v=|K\setminus B|=|B\setminus K|\) and \(E(K)=I(K)-I(B)\). Subtracting these equal masses gives
\[
E(K)=\int_{K\setminus B}(|x|^2-1)\,dx+\int_{B\setminus K}(1-|x|^2)\,dx\ge0.
\]
For \(0\le t\le1\), the outer shell cut off by radius \(1+t\) has volume \(\kappa_d((1+t)^d-1)\le D t\), where \(D=2^d\kappa_d\). The inequality follows from the binomial expansion and \(t^j\le t\) for every integer \(j\ge1\). If \(v>0\), set \(t=v/(2D)\le1\). The points of \(K\setminus B\) with radius greater than \(1+t\) have total volume at least \(v-Dt\) and each contributes at least \(t\) to the first integral. Hence \(E(K)\ge v^2/(4D)\); the same bound holds when \(v=0\). With (4), this proves
\[
c_0\delta^{2d}\le E(K)\le C_0\delta,\qquad \delta=d_H(K,B),\qquad c_0=\frac{(c_v/2)^2}{4D}>0.\tag{5}
\]
For the upper bound use the standard comparison \(|K\triangle L|\le A(d,R)d_H(K,L)\) for convex bodies contained in \(RB\), from Coupier and Davydov [3, Lemma A.3, arXiv v1 Lemma 10], a consequence of Groemer's Theorem (i) [4, p. 108]. Indeed \(|I(K)-I(L)|\le R^2|K\triangle L|\) by cancellation on the intersection. This gives (5) with \(C_0=R^2A(d,R)\), and also the continuity and boundedness of the energy on the normalized class.

### A one-step estimate

In orthogonal coordinates \(x=z+tu\) with \(z\in u^\perp\), a nonempty fiber of \(K\) is an interval of length \(\ell\ge0\) and midpoint \(m\). Its quadratic moment is \(\ell|z|^2+\ell m^2+\ell^3/12\). Centering the fiber therefore removes exactly \(\ell m^2\). Its reflected interval has midpoint \(-m\), so the symmetric-difference length is \(2\min(\ell,2|m|)\). The inequality \(\min(\ell,2|m|)^3\le4\ell m^2\) follows by considering the two possible minima. Empty or singleton fibers contribute zero. Denote the fiber symmetric-difference length by \(f(z)\) and its moment loss by \(g(z)\). Thus \(0\le f^3\le32g\). Both functions vanish outside the radius-\(R\) ball in \(u^\perp\). Fubini gives
\[
V=\int f=|K\triangle R_uK|,\qquad L=\int g=I(K)-I(S_uK),
\]
where \(R_u\) denotes reflection across \(u^\perp\). To relate the two integrals, let \(P=\kappa_{d-1}R^{d-1}\), the volume of that ball, and \(b=V/P\). The elementary inequality \((f-b)^2(f+2b)=f^3-3b^2f+2b^3\ge0\) yields after integration \(3b^2V\le32L+2Pb^3\), or \(V^3\le32P^2L\). Reflection preserves the normalized class, so (4) now gives
\[
I(K)-I(S_uK)\ge k\,d_H(K,R_uK)^{3d},\qquad k=\frac{c_v^3}{32P^2}>0.\tag{6}
\]
### Finding directions with a definite decrease

Let \(e\) be the cap center and choose a positive integer \(M>\pi/(2\theta)\). We need only transport \(e\) to each unit vector, not generate the whole rotation group. For a unit vector \(x\ne\pm e\), let \(w\) be the normalization of \(x-\langle x,e\rangle e\) and write \(x=\cos(t)e+\sin(t)w\), \(0<t<\pi\). Put \(h=t/(2M)\) and \(u=\cos(h)e+\sin(h)w\). Then \(u\in C\), and the product \(R_uR_e\) sends the vector at angle \(\lambda\) in the \((e,w)\)-plane to the vector at angle \(\lambda+2h\). Thus \((R_uR_e)^M e=x\). The cases \(x=e\) and \(x=-e\) require respectively no reflection and just \(R_e\). Each transport uses at most \(2M\) reflections with normals in \(C\).

Let \(h_K(x)=\max_{y\in K}\langle x,y\rangle\) be the support function. We use inclusion by support inequalities and the classical identity \(d_H(K,L)=\sup_{|x|=1}|h_K(x)-h_L(x)|\) [3, Lemma A.1]; [5, Theorem 4.3]. If every cap reflection has \(d_H(K,R_uK)\le D_0\), the support-function covariance implies \(|h_K(x)-h_K(R_ux)|\le D_0\) for each unit \(x\). Transporting along the reflections just constructed shows \(|h_K(x)-h_K(e)|\le2M D_0\) for every unit \(x\). The oscillation of \(h_K\) is at most \(4M D_0\).

The volume normalization ensures \(\min h_K\le1\le\max h_K\): a strict inequality in the opposite direction would place a ball of radius bigger than \(1\) in \(K\), or contain \(K\) in a ball of radius strictly less than \(1\), by the inclusion criterion. Consequently \(\delta\) is no bigger than the oscillation of \(h_K\). If \(\delta>0\) and all cap reflection displacements were smaller than \(\delta/(8M)\), the oscillation would be at most \(\delta/2\), a contradiction. Thus some \(u\in C\) satisfies \(d_H(K,R_uK)\ge\delta/(8M)\).

Since \(R_u x=x-2\langle u,x\rangle u\), expansion and Cauchy–Schwarz give \(\lVert R_ux-R_vx\rVert\le4\lVert x\rVert\lVert u-v\rVert\). Taking corresponding points in the images of \(K\) yields \(d_H(R_uK,R_vK)\le4R|u-v|\). Every \(v\) with \(|v-u|<\delta/(64RM)\) therefore satisfies \(d_H(K,R_vK)\ge\delta/(16M)\).

The cap can be chosen from any nonempty open subset of the support by taking a sufficiently small positive angular radius. Its compactness implies that \(q(s)>0\): cover it by finitely many balls of radius \(s/3\) centered in \(C\). Each has positive mass by support, and every radius-\(s\) ball centered in the cap contains one such smaller ball. Their minimum mass is a positive lower bound. Also \(q\) is nondecreasing. All these assertions hold for singular laws as well as absolutely continuous ones.

Average (6) over the indicated good ball. The loss is nonnegative everywhere, so
\[
\int [I(K)-I(S_vK)]\,d\nu(v)\ge k\left(\frac{\delta}{16M}\right)^{3d}q\left(\frac{\delta}{64RM}\right).
\]
For any \(0<\varepsilon\le E(K)\), (5) gives \(\delta\ge\varepsilon/C_0\). With the common constant
\[
c=\min\left\{\frac{k}{(16MC_0)^{3d}},\frac1{64RMC_0}\right\}>0,
\]
monotonicity of \(q\) yields
\[
\int [E(K)-E(S_vK)]\,d\nu(v)\ge c\varepsilon^{3d}q(c\varepsilon).\tag{7}
\]
In particular, taking \(\varepsilon=E(K)\) gives the same estimate with the energy as argument. At zero energy the right side is interpreted as zero and the loss is nonnegative. The constants are independent of the body and direction law.

### From drift to convergence speed

By the fiber calculation, the nonnegative energies are nonincreasing along each trajectory. They are bounded by \(R^2\kappa_d\) and measurable, as explained above. The finite prefix \((U_1,\ldots,U_k)\) and the next direction have product distribution. Fubini over this distribution and (7), applied for the fixed threshold \(\varepsilon\) to each state of energy at least \(\varepsilon\), give
\[
\mathbb E[E_k-E_{k+1}]\ge c\varepsilon^{3d}q(c\varepsilon)\,\mathbb P(E_k\ge\varepsilon).
\]
For states below the threshold only nonnegative loss is needed. This argument uses no conditional regularity or measurability of a body-dependent choice of favorable direction. Summing from \(k=0\) to \(n-1\), using \(E_n\ge0\) and monotonicity of the tail probabilities, proves (1).

The \(N_j\) in (2) are finite and nondecreasing by positivity and monotonicity of \(q\). Substitution of \(\varepsilon=2^{-j}\) and \(n=N_j\) into (1) gives a probability at most \(1/j^2\). Borel–Cantelli implies \(E_{N_j}<2^{-j}\) eventually almost surely, and the same inequality holds for all \(n\ge N_j\) by descent. Applying (5) gives (2) with \(C_1=c_0^{-1/(2d)}\). In particular the Hausdorff distance tends to zero.

For (3), suppose \(q(s)\ge a s^\beta\) for \(0<s<s_0\), with \(a,s_0>0\), \(\beta\ge0\). If \(0<\varepsilon\le E_0\), either \(c\varepsilon<s_0\) or \(q(c\varepsilon)\ge q(s_0/2)>0\). Since \(\varepsilon^\beta\le(1+E_0)^\beta\), in both cases
\[
q(c\varepsilon)\ge b_0\varepsilon^\beta,\qquad b_0=\min\{ac^\beta,q(s_0/2)/(1+E_0)^\beta\}>0.
\]
For \(\varepsilon>E_0\) the tail probability vanishes. Put \(p=3d+\beta>0\) and \(b_1=cb_0\). The tail bound is thus \(E_0/(nb_1\varepsilon^p)\) for every positive threshold. At times \(2^j\) use \(\varepsilon_j=(A j^2/2^j)^{1/p}\), with \(A=(1+E_0)/b_1\), so again the tail probabilities are at most \(1/j^2\). By Borel–Cantelli, almost surely \(E_{2^j}^p\le A j^2/2^j\) eventually. For \(2^j\le n<2^{j+1}\), descent gives
\[
E_n^p\le\frac{2A}{\log^2 2}\,\frac{\log^2(n+2)}{n}.
\]
Taking the \(1/p\) power and applying (5) proves (3), including \(\beta=0\).

Finally, for any convex body with nonempty interior and positive volume \(V_0\), the dilation by \(r=(\kappa_d/V_0)^{1/d}>0\) normalizes its volume. It is contained in some \(RB\). Dilation commutes with the centered-fiber operation: every nonempty fiber at \(z\) with endpoints given by midpoint \(m\) and length \(\ell\) becomes the fiber at \(rz\) with midpoint \(rm\) and length \(r\ell\), and empty fibers remain empty. Centered fibers determine the body uniquely. Hence the dilation of every iterate equals the corresponding normalized iterate. Hausdorff distances scale by \(r\); applying the normalized result gives the analogous rate for the centered ball of volume \(V_0\). This completes the proof. \(\square\)

## Related work

For continuous, compactly supported nonnegative functions, Burchard and Fortier [2, arXiv v4 Corollary 2.3(b) and Lemma 4.3(b)] prove qualitative convergence and strict expected Lyapunov decrease under a generating-support hypothesis. Their proof of Theorem 2.2, adapted to Steiner symmetrization in the proof of Corollary 2.3, uses a positive compactness-defined infimum in the probability summation (Eq. (4.4)). Their explicit rates (Corollary 5.4) concern uniform directions, including bounded measurable functions for the \(L^1\) estimate. Equations (6) and (7) quantify this prior Lyapunov method for convex bodies with arbitrary open-support laws. The classical geometric identities and probability summation are not new. Bianchi and Gronchi [1, §5.7] survey the earlier rate bounds. Kipp and Sagmeister [6, Remark 4.7] study generalized random Steiner processes and ask about quantitative random shaking, a different problem. We do not assert optimal exponents, answer the preceding density-based question, or extend the rate to arbitrary compact or measurable sets.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b7422b84aba1930b305657475ffb1cb9f8d7270c/results/geometry/coupier-davydov-open-support-random-steiner-rate/lean) verifies the theorem for actual Euclidean convex bodies, Lebesgue inertia and Hausdorff metric: cap existence, uniform constants independent of the law, body and process, all geometric and probability estimates, exact monotone cutoff, both almost-sure rates with deterministic prefactor, and volume normalization.

Three established inputs remain explicit: the support/Hausdorff identity and support-inclusion criterion [3, Lemma A.1]; [5, Theorem 4.3]; the upper symmetric-difference bound for bodies in a common radius-\(R\) ball [3, Lemma A.3]; [4, Theorem (i)]; and the classical centered-fiber Steiner operation as a map on the normalized class, jointly continuous in body and unit direction [3, Definition 2.1 and Lemma 2.1]; [7, p. 343, after Lemma 2.2]. The fiber description uniquely determines the map, as proved in Lean. Existence and continuity are known inputs; no novel drift, convergence, measurable selector or tail estimate is assumed.

[Google DeepMind's PaperLib](https://github.com/google-deepmind/formal-papers/blob/de2da4081b619ecc03c1e170aec8f6cecd4e4399/PaperLib/Geometry/Symmetrization/Basic.lean#L1030) verifies Steiner construction, volume preservation, inertia monotonicity and scaling, the [support/Hausdorff identity](https://github.com/google-deepmind/formal-papers/blob/de2da4081b619ecc03c1e170aec8f6cecd4e4399/PaperLib/Geometry/Symmetrization/Nikodym.lean#L108), [upper metric bound](https://github.com/google-deepmind/formal-papers/blob/de2da4081b619ecc03c1e170aec8f6cecd4e4399/PaperLib/Geometry/Symmetrization/Nikodym.lean#L422), and [joint Steiner continuity](https://github.com/google-deepmind/formal-papers/blob/de2da4081b619ecc03c1e170aec8f6cecd4e4399/PaperLib/Geometry/Symmetrization/DenseRounding.lean#L593) for bodies with interior. Its stronger [near-unit-ball inverse estimate](https://github.com/google-deepmind/formal-papers/blob/de2da4081b619ecc03c1e170aec8f6cecd4e4399/PaperLib/Geometry/Symmetrization/Nikodym.lean#L785) with exponent $2/(d+1)$ (no volume equality) differs from our all-pair bound; its [qualitative rounding criterion](https://github.com/google-deepmind/formal-papers/blob/de2da4081b619ecc03c1e170aec8f6cecd4e4399/PaperLib/Geometry/Symmetrization/DenseRounding.lean#L945) assumes frequent hits. [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/MeasureTheory/Measure/Lebesgue/Steiner/Convergence.lean#L541) gives deterministic sequences converging in symmetric-difference volume. Neither gives our rate or was imported or replayed. The [Mathlib source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Convex/Body.lean) is verbatim, with attribution and license.

## AI Usage

OpenAI Dot developed the cap-reflection argument, geometric drift estimates, original and revised convergence proofs, and Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying twenty-seven modules. This is AI review, not human peer review.

## Revision history

This revision uses a whole-body homothety and cap-to-point reflection transport instead of an inscribed ellipsoid and full rotation group generation. It simplifies the integral and rate arguments, makes scaling explicit, and adds verification and credits. The theorem is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/coupier-davydov-open-support-random-steiner-rate/note.pdf).


## References

1. Gabriele Bianchi and Paolo Gronchi. Symmetrizations. In Andrea Colesanti and Monika Ludwig (eds.), *Convex Geometry: Cetraro, Italy 2021*, Lecture Notes in Mathematics 2332, Springer, 2023, pp. 233–292. [DOI](https://doi.org/10.1007/978-3-031-37883-6_5).

2. Almut Burchard and Marc Fortier. Random polarizations. *Advances in Mathematics* 234:550–573, 2013. [DOI](https://doi.org/10.1016/j.aim.2012.10.010) · [arXiv:1104.4103v4](https://arxiv.org/abs/1104.4103v4).

3. David Coupier and Yu. Davydov. Random symmetrizations of convex bodies. *Advances in Applied Probability* 46(3):603–621, 2014. [DOI](https://doi.org/10.1239/aap/1409319551) · [arXiv:1211.1785v1](https://arxiv.org/abs/1211.1785v1).

4. H. Groemer. [On the symmetric difference metric for convex bodies](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.41/no.1/b41h1grm.pdf). *Beiträge zur Algebra und Geometrie* 41(1):107–114, 2000.

5. Peter M. Gruber. *Convex and Discrete Geometry*. Grundlehren der mathematischen Wissenschaften 336, Springer, 2007. [DOI](https://doi.org/10.1007/978-3-540-71133-9).

6. Christian Kipp and Ádám Sagmeister. Random convergence of generalized Steiner processes. Preprint, 2026. [arXiv:2610.05113v1](https://arxiv.org/abs/2610.05113v1).

7. Daniel A. Klain. Steiner symmetrization using a finite set of directions. *Advances in Applied Mathematics* 48:340–353, 2012. [DOI](https://doi.org/10.1016/j.aam.2011.09.004).
