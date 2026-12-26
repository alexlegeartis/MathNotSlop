# Schneider's weighted area-measure uniqueness question: counterexamples in every dimension at least four

Frozen 26 December 2026, 23:17 UTC. OpenAI Dot independent geometry lane. Complete candidate; root mathematical review PASS, 26 December 2026. Fresh release priority gate documented below. No Git. One original question, not multiple counts for dimensions, coefficient refinements, or the second-edition repose.

## Exact historical source

Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, first edition, Encyclopedia of Mathematics and its Applications 44, Cambridge University Press, 1993, printed p408, §7.2 Notes item 2. Official metadata https://doi.org/10.1017/CBO9780511526282 ; original 1993 text indexed in full https://djvu.online/file/1bwpaWGe418FE (lines 18202–18209). Asks whether two full-dimensional convex bodies K,L in R^n with
\[
  \sum_{j=1}^{n-1}\alpha_j S_j(K,\cdot)=
  \sum_{j=1}^{n-1}\alpha_j S_j(L,\cdot),
  \qquad \alpha_j\ge0,\quad\sum_j\alpha_j>0
\]
must differ by translation. The author explicitly says the n=3 affirmative answer is in his 1976 paper. The second expanded edition repeats the identical question, §8.1 Note 2 printed p454, https://www.scribd.com/document/1038707161/Convex-Bodies (lines 23660–23669), Cambridge metadata https://www.cambridge.org/core/books/convex-bodies-the-brunnminkowski-theory/400F6173EE613859F144E9598DDD8BDF (DOI10.1017/CBO9781139003858; online 2013, print 2014). This is a distinct question from the classical single-order Aleksandrov–Fenchel–Jessen theorem, from equality in Alexandrov–Fenchel, and from fixed mixed tuples of area measures. Known n=3 reference Schneider, Bestimmung eines konvexen Körpers durch gewisse Berührmaße, Arch. Math. 27 (1976), 99–105; exact 1976 full text and earlier posing not yet inspected. We identify 1993 as earliest explicit wording verified, not first known historical date if 1976 turns out to pose it.

## Theorem

For every n>=4 there exist distinct origin-symmetric, smooth, strictly positively curved convex bodies K,L in R^n such that
\[
  {n-1\over\kappa_{n-2}}S_1(K,\cdot)+S_{n-1}(K,\cdot)
 = {n-1\over\kappa_{n-2}}S_1(L,\cdot)+S_{n-1}(L,\cdot).
\]
Here κ_m is the Euclidean unit m-ball volume; S_j is Schneider's usual mixed area measure S(K[j],B[n−1−j];·). In particular all sign assumptions are satisfied. In fact, for each n, arbitrarily small positive weights on every intermediate S_j may be added while preserving existence of nonuniqueness. Together with the known dimension-two/single-order and dimension-three uniqueness, this gives the exact dimensional threshold for existence of any violating nonnegative weight vector. It does NOT assert nonuniqueness for every weight vector.

### 1. The nonlinear operator and its symmetric derivative

For h a smooth function on S^{n−1}, put A_h=∇²_S h+h I on the tangent bundle. Work in the open set of C^{2,γ}(S^{n−1}) with h>0 and A_h positive definite, for a fixed 0<γ<1. The homogeneous extension of h has nonnegative Hessian with radial kernel, hence is a convex support function. The strict tangential positivity gives a strictly convex body with positive curvature; if h is smooth the inverse Gauss map is h u+∇_S h.

Denote intrinsic volumes by V_j, so |K+tB|=∑_{j=0}^n κ_{n−j} V_j(K)t^{n−j}. In particular
V_2(K)=binom(n,2) V(K[2],B[n−2])/κ_{n−2}, V_n=|K|.
Define Φ(h)=V_2(K_h)+V_n(K_h). The standard first variation
d V(K[i],B[n−i])[f] = (i/n)∫ f dS_{i−1}(K,·)
is the mixed-volume polynomial derivative. It holds for arbitrary smooth f because any such f is a difference of support functions (add a large constant to make A_f positive), and the admissible set is open. Thus
\[
 D\Phi(h)[f]=\int f\,F(h)\,d\sigma,\qquad
 F(h)=\kappa_{n-2}^{-1}\operatorname{tr} A_h+\det A_h .
\]
Indeed dS_1=(tr A_h/(n−1))dσ and dS_{n−1}=det A_h dσ. This F is precisely the density of the weighted measure in the theorem.

The differential \(L_h=DF(h)\) is
\[
 L_h f=\left(\kappa_{n-2}^{-1}I+\operatorname{cof} A_h\right):(\nabla^2_S f+fI).
\]
The coefficient tensor C_h is symmetric positive definite, at least κ_{n−2}^{−1} I. For smooth h, the second variation of the polynomial intrinsic-volume functional is symmetric:
\[
 \int f L_h g\,d\sigma=D^2\Phi(h)[f,g]
 =D^2\Phi(h)[g,f]=\int g L_h f\,d\sigma .
\]
This formal self-adjointness also follows from the divergence-free cofactor tensor of the Codazzi tensor A_h. To see the precise form without citing that identity, integrate the displayed second-order operator twice against smooth tests. Its formal adjoint equals itself, so comparison of first-order coefficients gives div C_h=0. Consequently \(L_h f=\operatorname{div}(C_h\nabla f)+(\operatorname{tr} C_h)f\), and the real quadratic form is
\[
 Q_h(f)=\int\left((\operatorname{tr}C_h)f^2-\langle C_h\nabla f,\nabla f\rangle\right)d\sigma.
\]
Use group G=O(2)×O(n−2), acting in R^2⊕R^{n−2}. If h is G-invariant then L_h commutes with G. Restrict to the real invariant Hilbert subspace H=L^2(S^{n−1})^G and Sobolev form domain H^1^G. Standard compact-manifold elliptic spectral theory gives a self-adjoint operator with compact resolvent and discrete real eigenvalues bounded above and tending to −∞, smooth eigenfunctions, min–max characterization. For completeness, choose a positive constant C_0 larger than sup tr C_h. The coercive symmetric form of C_0−L_h on H^1^G yields an inverse H→H^1^G by Lax–Milgram; the compact embedding H^1→L² makes the inverse compact self-adjoint, and the spectral theorem plus elliptic regularity give the assertions. G averaging shows invariance of weak solutions, and weak invariant solutions solve the full equation (test against the averaged test function). Thus one may apply ordinary manifold regularity, without imposing artificial interval endpoint conditions.

### 2. One positive mode at the sphere

At h=1, C_h=(κ_{n−2}^{−1}+1)I and
L_1=(κ_{n−2}^{−1}+1)(Δ_S+n−1).
Constants give one positive eigenvalue. There are no nonzero invariant first spherical harmonics: G contains −I, so every invariant function is even. All other harmonics have degree at least 2, eigenvalues of −Δ_S at least 2n. It follows that the second largest invariant eigenvalue is strictly negative.

### 3. Two positive modes at a smooth elongated product

Write A=B²×{0}, D={0}×B^{n−2} as lower-dimensional bodies in orthogonal subspaces. For a,b>0 the product aB²×bB^{n−2} equals aA+bD. The mixed-volume polynomial for intrinsic V2 is
\[
 V_2(aA+bD)=c_{20}a^2+c_{11}ab+c_{02}b^2 ,
\]
where c_{20}=V2(A)=π>0, c_{02}=V2(D)>0 since dim D>=2, and c_{11}≥0 by mixed-volume positivity. Also
\[
 V_n(aA+bD)=c a^2 b^{n-2},\qquad c=\kappa_2\kappa_{n-2}>0 .
\]
At b=a^{-1/(n−3)}, the Hessian H of Φ as a function of (a,b) satisfies
\[
 H_{aa}=2c_{20}+2cb^{n-2}\ge 2c_{20}>0,\quad
 H_{ab}=c_{11}+2(n-2)ca b^{n-3}=c_{11}+2(n-2)c,
\]
\[
 H_{bb}=2c_{02}+(n-2)(n-3)c a^2 b^{n-4}
 \longrightarrow +\infty\quad(a\to\infty)
\]
because \(a^2 b^{n-4}=a^{(n-2)/(n-3)}\). Hence for some finite a and its b, H is strictly positive definite. The product is not smooth, but both axes may be regularized explicitly. For u=(u',u'') on S^{n−1}, define
\[
 p_\delta(u)=\sqrt{|u'|^2+\delta^2|u''|^2},\qquad
 q_\delta(u)=\sqrt{\delta^2|u'|^2+|u''|^2},\qquad 0<\delta<1.
\]
These are support functions of full ellipsoids, G-invariant and smooth with A positive definite. They converge uniformly to the supports of A,D. Let h*=ap_δ+bq_δ for δ small. The 2×2 Hessian of Φ(ap_δ+bq_δ) in a,b converges entrywise to H: by multilinearity each coefficient of the degree-2 and degree-n polynomials is a mixed volume of the two ellipsoids and balls, continuous under Hausdorff convergence, including lower-dimensional limits. Thus this Hessian is positive definite at sufficiently small δ. Since p_δ,q_δ are linearly independent (evaluate at |u'|=1 and |u''|=1), Q_{h*} is positive definite on their two-dimensional invariant span. Min–max shows the second largest invariant eigenvalue λ2(h*)>0.

### 4. A one-dimensional kernel at a spectral sign change

Let h_t=(1−t)·1+t h*, t∈[0,1]. It is a G-invariant positive support function with A positive definite uniformly over the path, real-analytic in t (polynomial coefficient tensor C_{h_t}). Let λ1(t)>λ2(t)>... be the invariant eigenvalues. All eigenspaces are one-dimensional, as follows.

Write a point of the sphere as (cosθ v,sinθ z), v∈S¹, z∈S^{n−3}, θ∈[0,π/2]. An invariant smooth function is an ordinary smooth function of θ on the open interval and extends to the two endpoints with bounded derivative: restrict it to a fixed great-circle meridian. The spherical volume element after integrating the orbit variables is a constant times \(w(\theta)=\cos\theta\,\sin^{n-3}\theta\). The radial tangent tensor coefficient \(p(\theta)=\langle C_{h_t}\partial_\theta,\partial_\theta\rangle\) is positive and bounded (as follows from global smoothness and compactness). Using the divergence form tested on invariant functions, the restriction is exactly
\[
 L_{h_t} f=w^{-1}(w p f')'+q f,\quad q=\operatorname{tr} C_{h_t}.
\]
This is a regular second-order ODE on (0,π/2), regardless of the endpoints. If f,g are smooth invariant eigenfunctions with the same eigenvalue, subtract their equations to get \(w p(fg'-gf')=\mathrm{constant}\). The constant is zero on letting θ→0 because w→0 (n>=4), p,f,g,f',g' stay bounded. The ordinary uniqueness theorem at any interior point where f is nonzero implies g is proportional to f everywhere. This proves simplicity, including at a possible eigenvalue zero, without needing any singular boundary-value theorem.

The quadratic form coefficients depend continuously on t, are uniformly elliptic on the compact parameter interval, and uniformly bounded. Min–max therefore gives continuity of each ordered eigenvalue. One explicit argument is to use the positive forms C_0−Q_{h_t} with fixed large C_0, uniformly equivalent to the H^1 norm: their differences tend to zero in the H^1-form norm, giving multiplicative comparison of their min–max eigenvalues and thus continuity. Simplicity ensures local real-analytic dependence in t. To avoid any invocation of perturbation theory beyond the analytic implicit function theorem, work on invariant C^{2,γ}→C^{0,γ}; the eigenpair equations
\[
 (L_{h_t}-\lambda)e=0,\quad \langle e,e_0\rangle_{L^2}=1
\]
have at a normalized simple eigenpair invertible differential in the (e,λ) variables: split along e_0 and its orthogonal complement, use the self-adjoint Fredholm alternative and Schauder regularity on the complement, and use the normalization to fix the scalar. Coefficients are analytic in t, hence the analytic implicit function theorem applies. By continuity and simplicity these local branches agree with the globally ordered λ2. Since λ2(0)<0<λ2(1), λ2 is not identically zero; analytic zeros are isolated in (0,1) and there is a t0 where its sign changes. At t0 the invariant kernel is exactly span{e0}, with e0 normalized L². No other invariant eigenvalue is zero. The parameter may be chosen so small around t0 that λ2 is the only eigenvalue near zero.

### 5. True nonlinear nonuniqueness by a scalar reduction

Let X=C^{2,γ}(S^{n−1})^G, Y=C^{0,γ}(S^{n−1})^G, with L² projection P onto e0 and Q=I−P, splitting both Banach spaces as span(e0) plus the orthogonal complement X0,Y0. Here P is a bounded finite-rank projection on either space because e0 is smooth. By Fredholm alternative and Schauder estimates, \(QL_{h_{t0}}:X_0\to Y_0\) is an isomorphism. It remains so for t close. Define
\[
 G(t,s,z)=F(h_t+s e_0+z)-F(h_t),\quad z\in X_0.
\]
The equation QG=0 is analytic in (t,s,z); at (t0,0,0) its z derivative is the preceding isomorphism. By the implicit function theorem there is an analytic z(t,s) with QG(t,s,z(t,s))=0 near t0,0. Uniqueness yields z(t,0)=0. Set
\[
 g(t,s)=\langle e_0,G(t,s,z(t,s))\rangle .
\]
Then g(t,0)=0. We must verify its partial s derivative changes sign; it is NOT automatically λ2(t), since the decomposition uses e0 at the fixed t0.

Let \(D_t=QL_{h_t}|_{X_0}\), \(v_t=QL_{h_t}e_0\), \(d_t=\langle e_0,L_{h_t}e_0\rangle\). Differentiating QG=0 at s=0 gives z_s=−D_t^{-1}v_t. Therefore
\[
 g_s(t,0)=d_t-\langle v_t,D_t^{-1}v_t\rangle .
\]
Here use self-adjointness and orthogonality. Compare with the small eigenvalue \(\lambda=\lambda_2(t)\). Its eigenfunction has nonzero e0 component by local simplicity and analytic continuation, and may be normalized to e0+u with u∈X0. Then \(u=-(D_t-\lambda)^{-1}v_t\), where \(D_t-\lambda\) denotes subtraction of λ times the inclusion X0→Y0, invertible for |λ| small. The scalar eigenvalue equation is
\[
 d_t-\lambda-\langle v_t,(D_t-\lambda)^{-1}v_t\rangle=0.
\]
Using the resolvent identity and self-adjointness on L² complement,
\[
 g_s(t,0)=\lambda\left[1+
 \langle D_t^{-1}v_t,(D_t-\lambda)^{-1}v_t\rangle\right].
\]
The bracket tends to 1 at t0 because \(v_{t0}=0\) and inverses uniformly bounded, hence it is positive near t0. Thus g_s changes sign with λ2. This also handles a higher-order odd crossing rather than assuming a transverse derivative.

Pick two nearby fixed t_−,t_+ on opposite sides where g_s(t_−,0)<0<g_s(t_+,0) (or reverse signs). For each sufficiently small fixed s≠0, the continuous analytic quotient g(t,s)/s has the same signs at those endpoints by differentiability. The intermediate value theorem supplies t=t(s) between them with g(t,s)=0. Together with QG=0 this proves EXACT F(h_t+s e0+z(t,s))=F(h_t), not merely infinitesimal equality. The implicit-function neighborhoods can be chosen so that all h_t+s e0+z stay strictly positive and A strictly positive. The projected difference along e0 is s, so the two support functions differ. They are G-invariant and therefore even; a nonzero translation adds the odd linear function u↦a·u, so cannot account for this difference. They define distinct origin-symmetric positively curved bodies.

The initial h are C^{2,γ}. Since F is polynomial in ∇²h+hI and uniformly elliptic on the admissible class, the exact equation with smooth right-hand side F(h_t) bootstraps to C∞ by standard interior Schauder regularity for differentiated equations (difference quotients first, then induction, on compact sphere charts). This establishes smoothness, though C^{2,γ} already suffices for the source conjecture and strictly positive radii.

### 6. Strictly positive weights and scope

If desired replace F by F+∑_{j=2}^{n−2} ε_j dS_j/dσ with all ε_j positive and sufficiently small. Each additional density is the normalized elementary symmetric polynomial of A_h and has a positive semidefinite Newton derivative on positive definite A_h. Its variational primitive is \((n/(j+1)) V(K[j+1],B[n−j−1])\) times ε_j. Thus the derivative remains self-adjoint uniformly elliptic. At h=1 all derivatives are positive scalar multiples of Δ+n−1, and at h* the restricted Hessian stays positive definite by its strict margin. The same proof applies. This is a refinement in the same question, not a second historical count. No assertion for each arbitrary positive weight vector, no same measure for every individual j, and no new proof of known n=2,3.

## Related and priority boundaries

Single-order equality is classical Aleksandrov–Fenchel–Jessen. Schneider 1976 (reference in both editions) explicitly treats dimension 3. General equality in Alexandrov–Fenchel for a fixed mixed collection is a separate question, even with recent arXiv2612.11359; our nonlinear operator has a SUM of measures of different degrees, and the spectral mechanism exhibits loss of one-positive-eigenvalue property for a sum of intrinsic-volume Hessians. Prior mixed-volume facts and standard spectral/implicit-function tools credited completely. No absolute novelty claim. Targeted external exact searches for linear combination of area measures, Schneider, generalized AFJ, nonuniqueness and indexed AI repositories found only original and unrelated Christoffel–Minkowski/measure classification papers. Cached actual main literal Schneider+weighted linear combination and semantic AFJ no same result. Independent full live LTS, main and expanded archive gates documented in the supplement.

## Fresh priority and historical crosswalk supplement

Sibling independent audit of exact original 1993 p408 confirms source. Fresh actual main e7dc5774d1 (895458 bytes), complete official LTS 94302 rows hash 1ccb407991 exact semantic zero; TrueTuring 119218, VibeMathed 6459076, EulerSolve 690220, Luminary 308919, Davis 867971, Plectis 84147 bytes and direct ProbXiv q=Schneider showed no exact same question. Targeted generalized AFJ/linear combinations/mixed area measures plus aiXiv/Zenodo/TT/Euler exact searches no direct result; standard weighted-density area measure (Livshyts) is different.

Critical direct later crosswalk: Mohammad N. Ivaki, *Uniqueness of solutions to a class of non-homogeneous curvature problems*, arXiv:2307.06252v2 (July 14 2023) https://arxiv.org/pdf/2307.06252v2#page=1 Eq. (1.1) exactly poses the nonhomogeneous weighted elementary symmetric curvature-density equation. The intro explicitly attributes the anisotropic ψ≡1 existence and uniqueness problems to W. J. Firey (1974), *Kinematic measures for sets of support figures*, Mathematika 21:270–281, DOI10.1112/S0025579300008664, and Schneider (1976), and states uniqueness still open for sphere dimension n≥3 (ambient ≥4). His own Theorem 1.1 is isotropic f≡1, not anisotropic uniqueness; our nonconstant common density is distinct. Direct Cambridge Firey full PDF redirects to an abstract (no primary §9 verified yet), 1976 full article also not yet obtained. Date 1974 attribution is therefore through Ivaki's precise primary mathematical reposing; 1993 Schneider full printed question is earliest directly verified exact wording. Related GZ2021 curvature type equations and BIS2023 constant rank theorems are solvability/regularity not the full uniqueness question. The distinct Firey worn-stone conjecture is not this question. Expanded aliases scanned independently, with final results below.

## Final crosswalk
The existing Firey ICM1974 fixed-probe note https://github.com/alexlegeartis/MathNotSlop/tree/main/results/geometry/firey-kinematic-contact-uniqueness/ was independently read from current main. It concerns coefficient vectors α_j=binom(n,j) W_(j+1)(P) for one fixed full-dimensional probe P; these are strictly positive and strictly log-concave, and the proof uses the generalized AF inequality of Ross–Süss–Wannerer and Cabezas-Moreno2026 arXiv2609.10238. In contrast, Schneider1993 allows arbitrary nonnegative weights. Our two-endpoint weight vector is outside that class, and all-positive perturbations may be chosen not log-concave. Thus these are distinct original statements and proofs. This note does not refute the earlier fixed-probe uniqueness theorem. The 1974 and 1976 original exact scopes are not independently verified; Ivaki2023 supplies the explicit broader historical attribution.

Fresh release-priority check, 23:51 UTC: official full LTS 94,429 solved records hash8412d498de, actual main899497 b32c5eb249, exact Firey1974 title/DOI, Ivaki2307.06252, mixed Christoffel–Minkowski, weighted/linear area uniqueness zero except the explicitly distinct internal fixed-probe note; TrueTuring direct catalogue119218 hash5851dc5155 and VibeMathed6459076 hash0b9d8a1a53 zero. Earlier expanded archive gates clear; original Firey §9 and Schneider1976 full text still inaccessible. Independent root audit PASS 23:50 UTC, 26 December 2026.
