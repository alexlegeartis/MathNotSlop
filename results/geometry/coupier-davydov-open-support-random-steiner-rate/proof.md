# Quantitative random Steiner symmetrization under open-support laws (2012)

## Problem and scope

In the second paragraph of §6, p. 21, of [Coupier–Davydov, *Random symmetrizations of convex bodies*, arXiv:1211.1785v1 (2012)](https://arxiv.org/pdf/1211.1785v1#page=21), the authors consider i.i.d. directions whose common distribution has support containing a nonempty open subset of the sphere. They ask, “Is this condition sufficient to receive an assessment of speed of convergence?” The question is repeated in [the 2014 published article, §6, p. 619](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EDBD3042F41BB072DC2EF468D0E4BC99/S000186780000728Xa.pdf/random-symmetrizations-of-convex-bodies.pdf#page=17). Both pages were directly inspected. This is the convex-body Steiner question for open-support i.i.d. direction laws, not the preceding exponential-rate question under a density hypothesis, nor the subsequent questions about general compact or measurable sets, comparison with Minkowski rates, or deterministic sequences.

[Burchard and Fortier (2012/2013)](https://arxiv.org/pdf/1104.4103v4#page=15) already establish qualitative convergence under a generating-support hypothesis, and their compactness-based expected-decrease infimum yields an implicit tail estimate. We obtain a concrete lower bound on that type of drift in terms of the small-ball masses of the direction law.

## Theorem

Let \(K_0\subset RB\) be a convex body of volume \(\kappa_d\), where \(d\ge2,\ R\ge1,\ B\) is the Euclidean unit ball and \(\kappa_d=|B|\). Let \(K_n=S_{U_n}K_{n-1}\), with independent identically distributed directions of law \(\nu\) on the sphere and \(\operatorname{supp}\nu\) containing a nonempty open set. Choose a closed spherical cap \(C\) of angular radius \(0<\theta\le\pi/4\) contained in that open set, and set

\[
 q(s)=\inf_{u\in C}\nu\{v\in S^{d-1}:|v-u|<s\}.
\]

Then \(q(s)>0\) for \(s>0\). There are constants \(c,C_1>0\) depending only on \(d,R,\theta\) such that, with

\[
 E_n=\int_{K_n}|x|^2\,dx-\int_B |x|^2\,dx,
\]

for \(n\ge1,\ \varepsilon>0\),

\[
 \mathbb P(E_n\ge\varepsilon)\le\frac{E_0}{nc\varepsilon^{3d}q(c\varepsilon)}.
\]

For \(j\ge1\) set

\[
 N_j=\left\lceil
 \frac{(1+E_0)j^2\,2^{3dj}}{c\,q(c2^{-j})}
 \right\rceil .
\]

Almost surely for all sufficiently large \(j\), every \(n\ge N_j\) satisfies \(d_H(K_n,B)\le C_1\,2^{-j/(2d)}\). If \(q(s)\ge a s^\beta\) for all sufficiently small \(s>0\) with \(a>0,\ \beta\ge0\), this implies

\[
 d_H(K_n,B)=O\left(\left(\frac{\log^2(n+2)}{n}\right)^{1/[2d(3d+\beta)]}\right)
 \quad\text{almost surely}.
\]

The first estimate is a law-dependent rate even without any power lower bound on \(q\). Other positive volumes reduce to this normalization by dilation.

## Uniform geometric estimates

All Steiner iterates preserve volume and containment in \(RB\): every fiber of a body within \(RB\) is contained in the corresponding centered interval of \(RB\), and centering that fiber does not exceed this interval. Write \(I(K)=\int_K |x|^2\,dx\), \(E(K)=I(K)-I(B)\), and \(\delta=d_H(K,B)\). We show

\[
 c_0\delta^{2d}\le E(K)\le C_0\delta
\]

with positive constants depending only on \(d,R\).

John's ellipsoid theorem gives an ellipsoid \(F\subset K\subset z+d(F-z)\), with \(z\) the center of \(F\), so \(|F|\ge\kappa_d d^{-d}\). All semiaxes are at most \(R\) because \(F\subset RB\), hence the least is at least \(r=d^{-d}R^{-(d-1)}\). Thus \(B(z,r)\subset K\), without requiring that the origin belong to \(K\).

Given two bodies \(K,L\) of the normalized class, let \(s=d_H(K,L)>0\). The support-function characterization of Hausdorff distance gives, after interchanging \(K,L\) if necessary, a unit direction \(v\) with \(h_K(v)-h_L(v)=s\). Let \(x\) attain \(h_K(v)\) and set \(t=s/(4R)\le1/2\). The ball \((1-t)x+tB(z,r)\) lies in \(K\) by convexity, and all its points have \(v\)-coordinate at least \(h_K(v)-2Rt=h_L(v)+s/2\), so it is disjoint from \(L\). Consequently

\[
 |K\triangle L|\ge\kappa_d (sr/(4R))^d. \tag{A}
\]

Here \(\triangle\) denotes symmetric difference. For \(L=B\), let \(v_0=|K\setminus B|=|B\setminus K|\). Equality of volumes gives

\[
 E(K)=\int_{K\setminus B}(|x|^2-1)\,dx+
       \int_{B\setminus K}(1-|x|^2)\,dx\ge0.
\]

For \(0\le t\le1\), the exterior shell \(0\le |x|^2-1\le t\) has volume at most \(C_dt\) for a suitable \(C_d\ge\kappa_d\). If \(v_0>0\), choose \(t=v_0/(2C_d)\le1\). The first integral is at least \(t(v_0-C_dt)=v_0^2/(4C_d)\). Combining with (A) yields \(E(K)\ge c_0\delta^{2d}\), also true for \(v_0=0\). Conversely, for \(\delta\le1\), the support-function sandwich \((1-\delta)B\subset K\subset(1+\delta)B\) gives \(|K\triangle B|\le C_d'\delta\), hence \(E(K)\le R^2|K\triangle B|\le C_0\delta\). For \(\delta\ge1\), the upper estimate follows from \(E(K)\le\kappa_dR^2\).

## Inertia loss from reflection movement

Let \(R_u\) denote reflection across \(u^\perp\). A fiber of \(K\) in direction \(u\) is an interval of length \(\ell\) and midpoint coordinate \(m\). Its quadratic moment decreases by exactly \(\ell m^2\) under centering. Its symmetric difference in length from its own reflected interval is \(2\min(\ell,2|m|)\). The pointwise bound \(\min(\ell,2|m|)^3\le4\ell m^2\) follows by considering the two cases \(\ell\le2|m|\) and \(\ell\ge2|m|\). Thus Fubini, Hölder, and the bound \(\kappa_{d-1}R^{d-1}\) for the projection volume give

\[
 |K\triangle R_uK|^3
 \le32(\kappa_{d-1}R^{d-1})^2[I(K)-I(S_uK)].
\]

Since \(R_uK\) belongs to the same normalized class, (A) gives, with \(c_2>0\) depending only on \(d,R\),

\[
 I(K)-I(S_uK)\ge c_2\,d_H(K,R_uK)^{3d}. \tag{B}
\]

## Finite reflection generation inside the open support

Choose an orthonormal basis \(e_1,\ldots,e_d\) with cap center \(e_1\). A rotation through angle \(t\), \(|t|\le2\theta\), in the \((e_1,e_j)\)-plane is the product of reflections whose normals are \(e_1\) and \(\cos(t/2)e_1+\sin(t/2)e_j\), both in \(C\); the order determines the sign of the rotation. Let \(M=\lceil\pi/(2\theta)\rceil\). Splitting a general angle of absolute value at most \(\pi\) into at most \(M\) steps shows that any rotation in an \((e_1,e_j)\)-plane is a product of at most \(2M\) reflections with normals in \(C\). A rotation in another coordinate plane is a conjugate of one of these by a rotation in an \((e_1,e_k)\)-plane, so requires at most \(6M\) reflections. Givens elimination decomposes an arbitrary \(SO(d)\) rotation into at most \(d^2\) coordinate-plane rotations: eliminate lower triangular entries, then pair the even number of minus signs on the diagonal using rotations through \(\pi\). Every element of \(SO(d)\) is therefore a product of at most \(L=6Md^2\) reflections with normals in \(C\).

Volume normalization implies \(\min h_K\le1\le\max h_K\). The range of \(h_K\) is thus at least \(\delta=d_H(K,B)\). Choose a rotation \(Q\in SO(d)\) taking a minimizing direction of \(h_K\) to a maximizing direction, which is possible since \(d\ge2\). We then have \(d_H(K,QK)\ge\delta\). The reflection word just constructed and orthogonal invariance of \(d_H\) give by the triangle inequality a direction \(u\in C\) satisfying \(d_H(K,R_uK)\ge\delta/L\).

For unit directions \(u,v\), the operator norm bound \(\|R_u-R_v\|\le4|u-v|\) follows from the rank-one formula \(R_u=I-2uu^\mathsf T\), so \(d_H(R_uK,R_vK)\le4R|u-v|\). Hence for \(|u-v|<\delta/(8RL)\), the movement \(d_H(K,R_vK)\ge\delta/(2L)\).

The function \(q(s)\) is nondecreasing. To see it is strictly positive, cover the compact cap \(C\) by finitely many balls of radius \(s/3\) centered in \(C\). Each has positive mass by the support condition; every ball of radius \(s\) centered in \(C\) contains at least one such smaller ball. Their minimum mass is positive.

Using (B) on the directions in the ball of radius \(\delta/(8RL)\) around \(u\) and averaging gives

\[
 \mathbb E_\nu[I(K)-I(S_UK)]
 \ge c_2(\delta/(2L))^{3d}q(\delta/(8RL)).
\]

The previously established inequality \(E(K)\le C_0\delta\), monotonicity of \(q\), and choice of a sufficiently small common constant \(c>0\) depending only on \(d,R,\theta\) give the law-dependent drift

\[
 \mathbb E_\nu[E(K)-E(S_UK)]\ge c E(K)^{3d}q(cE(K)).
 \tag{C}
\]

Interpret the right-hand side as zero for \(E(K)=0\), in which case the body is the ball.

## Speed of convergence

The fiber identity implies that \(E_n\) is pathwise nonincreasing and nonnegative. By (C) and independence, the conditional expected decrease at time \(k\) is at least \(cE_k^{3d}q(cE_k)\). For \(n\ge1\) and \(\varepsilon>0\), telescoping expectation gives

\[
 \begin{aligned}
 E_0&\ge\sum_{k=0}^{n-1}\mathbb E[E_k-E_{k+1}]\\
 &\ge c\varepsilon^{3d}q(c\varepsilon)
              \sum_{k=0}^{n-1}\mathbb P(E_k\ge\varepsilon)\\
 &\ge nc\varepsilon^{3d}q(c\varepsilon)\mathbb P(E_n\ge\varepsilon).
 \end{aligned}
\]

This proves the stated probability bound. For \(\varepsilon>E_0\) the probability is zero. All \(N_j\) are finite and nondecreasing because \(q\) is positive and nondecreasing. The probability bound at \(n=N_j,\ \varepsilon=2^{-j}\) gives \(\mathbb P(E_{N_j}\ge2^{-j})\le1/j^2\). By Borel–Cantelli, almost surely \(E_{N_j}<2^{-j}\) for all sufficiently large \(j\), and monotonicity extends this to all \(n\ge N_j\). The inequality \(c_0d_H(K_n,B)^{2d}\le E_n\) proves the stated almost-sure rate.

If \(q(s)\ge as^\beta\) for all sufficiently small \(s>0\), then \(N_j\le C'j^2 2^{(3d+\beta)j}\) for all large \(j\). Choose the largest \(j\) for which the latter expression is at most \(n\). This gives \(2^{-j}=O((\log^2(n+2)/n)^{1/(3d+\beta)})\), proving the displayed power-type bound.

## Related Work

[Burchard–Fortier, *Random Polarizations*, arXiv:1104.4103v4, Corollary 2.3(b), Lemma 4.3(b), and Eq. (4.4)](https://arxiv.org/pdf/1104.4103v4#page=15) establish strict expected Lyapunov decrease under a generating support condition and derive summable tail probabilities from the positive compactness-defined infimum \(h(\varepsilon)\). Their [Corollary 5.4](https://arxiv.org/pdf/1104.4103v4#page=19) gives explicit power rates under uniform directions. The geometric bounds and finite cap-reflection generation in the present proof replace an implicit variational minimum by the explicit quantitative drift (C) in terms of local small-ball masses. We do not claim new qualitative convergence or a new general Lyapunov method, nor optimal rates, universal law-independent power rates, exponential rates for singular laws, or convergence speeds for arbitrary compact or measurable sets.

## AI Usage

OpenAI Dot developed the cap-reflection argument, geometric drift estimates, the convergence proof, and the exposition.

## AI Reviewers

A separate OpenAI researcher independently checked the original question in the 2012 and 2014 texts, the uniform geometric bounds, reflection generation, probabilistic argument, and distinction from the Burchard–Fortier results. A scoped priority search found no earlier explicit estimate of this form in the sources examined. No exhaustive priority guarantee, human peer review, or formal proof-assistant verification is claimed.
