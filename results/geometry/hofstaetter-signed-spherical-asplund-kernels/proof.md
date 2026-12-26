# Hofstätter 2021: convexity forces positive spherical kernels; finite radial tests characterize the spherical Asplund class

Root mathematical and source review PASS on December 26, 2026. No absolute priority claim. Research led by OpenAI Dot.

## Original questions and priority

1. **Exact historical question:** Georg C. Hofstätter, *Isoperimetric Problems for Minkowski Valuations*, TU Wien dissertation, August 2021, Chapter 4 §4.2, printed p.42, PDF page47. Direct author thesis: https://repositum.tuwien.at/bitstream/20.500.12708/18658/1/Hofstaetter%20Georg%20C%20-%202021%20-%20Isoperimetric%20problems%20for%20Minkowski%20valuations.pdf#page=47 ; institutional record https://repositum.tuwien.at/handle/20.500.12708/18658 . The exact question asks whether Theorem 4.0.1 extends to measures nonnegative up to addition of a linear measure when restricted to finite convex functions. In its final phrase: “it remains to prove that convoluting with μ preserves convexity.” Source p37 Theorem4.0.1 constructs monotone Asplund endomorphisms from nonnegative centered zonal measures. Source Theorem3.1.2 identifies the weakly monotone Minkowski generators as centered zonal measures nonnegative modulo linear measure. The proposed finite-function extension is false, and in fact **positivity is necessary and sufficient**, even when convexity is tested only on smooth globally Lipschitz convex functions. This is the one exact newly resolved source question proposed for review.

2. Related original question in the same thesis (next paragraph) and Georg C. Hofstätter and Franz E. Schuster, *Blaschke–Santaló inequalities for Minkowski and Asplund endomorphisms* (arXiv:2101.07031, 2021), author PDF https://www.dmg.tuwien.ac.at/schuster/BlSantMinkEnd.pdf#page=18 , §3 printed p18. They ask whether additional monotone Asplund endomorphisms exist and if preservation of convex-body indicators helps characterize the spherical ones. This was substantially answered by Georg C. Hofstätter and Jonas Knoerr, *Equivariant Endomorphisms of Convex Functions*, J. Funct. Anal. (2023), doi:10.1016/j.jfa.2023.109922, arXiv:2207.09758v1 (20 July 2022), https://arxiv.org/pdf/2207.09758#page=27 . Their Theorem C describes all monotone, radially equivariant and SO(n)-equivariant maps on Conv_(0), and Corollary5.3 characterizes the spherical family within this subclass by a common scalar action on **all** radially symmetric convex functions. In particular compact radially supported measures off the unit sphere provide other monotone Asplund endomorphisms mapping indicators to indicators. Therefore do not count as a new independent full historical question. Our companion sharp improvement removes the *assumed radial equivariance altogether*, replaces their infinitely many radial tests by three explicit ones, and also gives an exact single ball test for indicator preservation. Credit Lemma3.5 in the 2022 preprint/2023 paper for the positive measure representation; their theorem does not impose merely convexity-preservation in part1.

Priority checks: actual MathNotSlop main README blob c250341a9dae9136e68b038e6f989d80dc05663f (854436 characters) had no Asplund endomorphism, 2101.07031, 2207.09758 or convex-functions-endomorphism match. The project research catalogue and prior attempt records showed no exact duplicate. Full official Left to Solve 93,585 rows, VibeMathed 1,546 rows (19:54 UTC) scanned for both source identifiers, endomorphism and dissertation title with zero exact matches. Targeted modern literature, author bibliography, aiXiv, Zenodo, ProbXiv, EulerSolve, TrueTuring/Omega mdbook, AIRR and Hexagon searches found the 2023 characterization described above and no exact positivity-by-convexity or finite-test theorem. The 2023 primary PDF Lemma3.5 and Cor5.3 checked directly. No absolute novelty claim. A prior proof covering unrestricted non-radially-equivariant endomorphisms would require reconsideration.

## 1. Sharp signed-kernel theorem

Take n≥3 (source's standing dimension). Fix a pole e∈S^{n−1} and a finite signed SO(n−1)-invariant Borel measure μ on the sphere, where SO(n−1) fixes e. For finite real-valued convex φ on R^n, set
    C_μ φ(ru)= ∫_{S^{n−1}} φ(r R_u v)dμ(v), r>0,
where R_u e=u; at 0 set C_μ φ(0)=μ(S^{n−1})φ(0). Zonal invariance implies independence of the rotation. The origin limit agrees because φ is continuous uniformly on a small ball. This is the original convolution (thesis (4.6), paper (2.16)), now well-defined for finite convex functions and signed measures.

**Theorem A.** The following are equivalent:
(a) C_μ maps every finite convex function to a convex function;
(b) C_μ maps every smooth globally Lipschitz finite convex function to a convex function;
(c) μ is a nonnegative measure.
No centering assumption needed for this equivalence; centering is required for translation invariance on the log-concave side and can be added as in the source.

(c)⇒(a) is precisely the convexity part of Hofstätter–Schuster Proposition3.3 (thesis Proposition4.1.2), which holds for any nonnegative zonal finite measure, regardless of its first moment. (a)⇒(b) trivial. We prove (b)⇒(c), using only convexity along the ray through the pole.

Let σ denote rotation-invariant probability measure on S^{n−1}. For ε∈(0,1/2), choose a nonnegative smooth real function b_ε with support in (1−ε,1+ε) and b_ε(1)>0. Choose g_ε with g_ε''=b_ε, e.g.
    g_ε(s)= ∫_{−∞}^s (s−t)b_ε(t)dt.
It is smooth, convex and globally Lipschitz (its derivative is bounded by the mass of b_ε). For any a∈S^{n−1}, test φ(y)=g_ε(a·y). Along x=re, the defining rotation can be identity; its second radial derivative at r=1 is
    (C_μφ(re))''|_{r=1} = ∫ (a·v)^2 b_ε(a·v) dμ(v).
Differentiation under the finite signed measure is allowed by bounded derivatives on compact r and sphere. By (b) this is nonnegative for each a.

The constant Z_ε=∫_{a∈S^{n−1}}(a·v)^2 b_ε(a·v)dσ(a) is independent of v by rotation invariance and positive, by b_ε(1)>0. Hence
    K_ε(a,v)=(a·v)^2 b_ε(a·v)/Z_ε
is a symmetric nonnegative kernel with integral one in either variable and support inside |a−v|<√(2ε). For any continuous nonnegative ψ on the sphere, Fubini gives
    0 ≤ ∫ ψ(a)[∫ K_ε(a,v)dμ(v)]dσ(a)
      = ∫ [∫ ψ(a)K_ε(a,v)dσ(a)]dμ(v).
The bracket differs uniformly from ψ(v) by its modulus of continuity at √(2ε), so the limit is ∫ψ dμ≥0. Since μ is finite signed, this is equivalent to μ≥0. QED.

**Explicit counterexample within the literal source class.** Let
    μ=δ_e − n(e·v) dσ(v).
This is zonal and centered since ∫v(e·v)dσ(v)=e/n. Adding n(e·v)dσ(v), a linear measure, gives δ_e≥0. The signed measure is not positive: it has strictly negative density on the open positive hemisphere away from e. Choose a smooth nonnegative nonzero bump b supported in (1/4,3/4), choose g''=b as above, and φ(y)=g(e·y). Then the radial second derivative at r=1 is
    b(1) − n∫ (e·v)^3 b(e·v)dσ(v)
    = −n∫ (e·v)^3 b(e·v)dσ(v)<0,
since the integral has positive density on an open spherical band. Thus the original proposed extension fails even on smooth Lipschitz φ. If one specifically wants a strongly convex finite φ with full-dimensional dual log-concave f, add δ|y|² for small δ>0. The contribution to the radial second derivative is 2δ μ(S)=2δ, so it remains negative. This gives a smooth uniformly strictly convex φ with quadratic growth plus a bounded-slope term; its conjugate is finite everywhere and exp(−φ*) is proper coercive log-concave. The Legendre identification h(f)=φ is exact.

## 2. Three radial tests and indicator-preservation

Write F=Conv_(0)(R^n) for the proper lsc convex functions finite in a neighborhood of 0; they may be extended-valued elsewhere. Legendre transformation identifies F with the support-function representation h(f)=(-log f)^* of proper coercive upper-semicontinuous log-concave functions LC_c. Under this duality Asplund addition becomes pointwise addition, monotonicity retains its direction, continuity is epi-continuity, and translation invariance becomes invariance under adding linear functions. Let T:F→F be continuous, additive, monotone, SO(n)-equivariant and invariant under adding linear functions. Thus T is the dual of an arbitrary monotone Asplund endomorphism, with NO radial equivariance assumed.

**Theorem B.** T is one of the sphere-kernel endomorphisms of Theorem3 / Theorem4.0.1 if and only if there is c≥0 with
     T(1)=c,     T(|·|)=c|·|,     T(|·|²)=c|·|².
Moreover the two statements "T maps every compact convex support function to a compact convex support function" and "T maps |·| to b|·| for some b≥0" are equivalent, independently of the three-test condition.

Proof of finite-valued reduction, useful in both assertions. If T(1) or T(|·|) is globally finite, additivity T(0)+T(g)=T(g) for this input g gives T(0)=0 globally. Let φ be finite convex. For integer k≥1, T(φ/k)=T(φ)/k by additivity, also in the extended-valued sense. Since φ/k→0 locally uniformly and thus epi, epi-continuity gives T(φ)/k epi→0. If dom T(φ) were not dense, a point outside the closed domain could not have any recovery sequence with finite values for this epi-limit. A convex subset of R^n with dense closure has full interior R^n (e.g. any x lies in the interior of a simplex with vertices from the subset), so dense domain forces Tφ finite everywhere. Therefore T restricts to a continuous additive monotone map on finite convex functions. Epi-convergence to a finite convex function is locally uniform (standard convex convergence; Hofstätter–Knoerr Lemma2.1). By their Lemma3.5 p10 there exists for each x a unique compactly supported nonnegative measure μ_x such that
      Tφ(x)=∫ φ(y)dμ_x(y)
for every finite convex φ. They prove this via the associated Goodey–Weil distribution; uniqueness follows as C_c^∞ functions are differences of two finite convex functions (add a sufficiently large |y|²). Lemma3.4 or uniqueness and rotation equivariance give μ_{Rx}=R#μ_x. Linear-addition invariance forces ∫y dμ_x(y)=0 since Tℓ=T0=0. Furthermore T(1)+T(−1)=T0=0 means both are finite affine negatives of each other and rotationally invariant, so T(1)=c a constant. Monotonicity gives c≥0.

Under the three conditions, the mass and the first two radial moments are μ_x(R^n)=c, ∫|y|dμ_x=c|x|, ∫|y|² dμ_x=c|x|². Thus
      ∫ (|y|−|x|)² dμ_x(y)=0.
For c=0 all μ_x=0, so T vanishes on finite functions and, by finite-function density + continuity, everywhere. For c>0, μ_x is supported on |y|=|x|; in particular μ_0=cδ_0.

For r>0, ν_r=(y↦y/r)#μ_{re} is a positive measure on the sphere, zonal by equivariance and centered. Then
     Tφ(ru)=∫ φ(r R_u v)dν_r(v),
the only unfinished point being whether ν_r is independent of r. Consider any compact convex K and h_K its finite support function, which is positive 1-homogeneous (not necessarily nonnegative). Let F_r(u)=T h_K(ru)/r. Since T h_K(0)=0 and T h_K is convex, for 0<r<s,
     F_r(u)≤F_s(u) for every u.
Both sides continuous in u. On the other hand SO(n)-equivariance and the uniform rotation average of h_K at fixed radius give
     ∫ F_r(u)dσ(u)=c∫ h_K(v)dσ(v),
independent of r. The identity follows by replacing R_u by Haar rotation R (integrand independent of its choice on a coset) and Fubini, ∫h_K(Rv)dR=∫h_Kdσ for each v. A nonnegative continuous difference F_s−F_r with zero mean is identically zero. At u=e this implies ∫h_K dν_r=∫h_K dν_s for all K. Such functions separate finite measures: any smooth function p on the sphere becomes a support function after adding a sufficiently large constant M (spherical Hessian plus pI positive semidefinite); subtract the support function M of a ball. Smooth functions uniformly approximate continuous functions. Thus ν_r=ν_s for all r,s>0. Let ν denote the common measure. Then T is exactly spherical convolution with the nonnegative centered zonal ν for every finite φ. Since finite convex functions are epi-dense in F (Moreau envelopes, e.g. source Lemma2.2), and both T and the spherical convolution are epi-continuous on F by Hofstätter–Schuster Proposition3.3, the operators agree on F. The converse follows directly from the integral. No reliance on a dilation equivariance assumption.

Proof of the indicator test. Mapping |·|=h_{B} to a compact convex support function forces T|·| rotationally symmetric and positively homogeneous, hence of the form b|·| with b≥0. Conversely suppose this ball test holds; the finite-valued reduction above gives positive μ_x and compact support. Then ∫|y|dμ_x=b|x|, so μ_0 is supported at 0. For every h_K we again have T h_K(0)=0 and F_r(u)=T h_K(ru)/r nondecreasing. Even without concentration of μ_x on a sphere, rotation averaging yields
     ∫ F_r(u)dσ(u)= [r^{-1}∫ |y|dμ_{re}(y)]∫ h_K(v)dσ(v)
                   = b∫ h_K(v)dσ(v).
Thus F_r independent of r as before; T h_K is finite convex, continuous and positively homogeneous, exactly a compact convex support function. If b=0 this permits a singleton. This conclusion identifies indicator-preservation without assuming radial equivariance.

**Indicator preservation alone still does not select the spherical class.** Use the positive radial probability measure which puts weight 1/2 on the uniform measure on each sphere of radii 1/2 and 3/2. Define
     Tφ(x)= (1/2)∫ φ((|x|/2)v)dσ(v) +(1/2)∫ φ((3|x|/2)v)dσ(v).
It is a monotone endomorphism by Hofstätter–Knoerr Theorem C (also a finite combination of dilation and nonnegative spherical convolution). It fixes constants and |·|, maps all support functions exactly as spherical uniform averaging does, but T|·|²=(5/4)|·|². Hence it is not a single spherical convolution. The existence of such examples is already in the 2023 result and is credited accordingly. It demonstrates why the quadratic radial test genuinely matters when only the lower tests are imposed.

## Scope
Theorem A fully answers the 2021 thesis's separate signed finite-convex convolution question, and works even without centeredness. Theorem B upgrades the prior 2023 characterization, including its dilation-equivariance assumption, and provides a useful one-ball indicator criterion. The 2021 broad existence/classification question is NOT counted a second time: its core existence and sufficient properties are prior. No claim that all monotone Asplund endomorphisms are sphere-supported, nor a classification of all positive kernels, nor any claim of a universal functional Santaló inequality for signed measures.
