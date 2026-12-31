# Ellipsoid rigidity of first-order Euclidean magnitude

[Meckes 2019 Conjecture 5](https://arxiv.org/pdf/1904.08923#page=4). General first variation from [Pendyala 2026](https://arxiv.org/abs/2610.13958) and known ellipsoid energy [Carando et al.](https://arxiv.org/abs/1312.0678) credited. The full ellipsoid equality characterization was already proved by [He, 10 December 2026](https://worldresearchstate.com/research/papers/WRS-P005029/v/1/). This note gives an alternative proof. See [typeset proof](note.pdf).

## Theorem

For every nonempty compact convex body K⊂R^d,
`D(K):=lim_{t↓0}[Mag(tK)-1]/t`
exists and satisfies `D(K)≤V_1(K)/2`, with equality exactly for ellipsoids (including segments and points, when allowing lower-dimensional bodies in their affine hull). In particular all nonellipsoidal full-dimensional bodies give strict counterexamples in every d≥2, including centrally symmetric cubes and analytic positively curved nonquadratic support bodies. The old numerical identity is false; the limit nevertheless exists for all K.

## Proof, with elementary independent identity

Work in affine hull, assume positive dimension d and nonempty interior. Let σ be spherical probability measure and c_d=∫|u·e|dσ(u)>0, e any unit vector; ρ=σ/c_d. Put a(u)=min_{x∈K}u·x, b(u)=max_{x∈K}u·x, w=b−a. Use Crofton parameter space of oriented cuts A={(u,s):u∈S^{d−1}, a(u)<s<b(u)} and measure dm=dρ ds (counting both orientations with this consistent normalization).
For x,y∈K,
`|x-y| = ∫_A |1_{u·x≤s}−1_{u·y≤s}| dm`,
since integrating in s gives |u·(x−y)|. Also m(A)=∫w dρ=V_1(K)=:L by the mean width formula (c_d=2κ_{d−1}/(dκ_d)). Alternatively uniqueness of rigid-motion-invariant degree-one valuation and segment normalization shows exactly L=V_1.

For a finite signed atomic measure ν=Σ_i q_iδ_{x_i} with Σq_i=1, put F_ν(u,s)=ν{x:u·x≤s}, which need not lie in [0,1]. Define `J(ν)=∫_A(F_ν−1/2)^2 dm`, `δ=inf_ν J(ν)≥0`. Then its distance energy
`I(ν)=∫∫ |x-y|dν dν = ∫_A 2F_ν(1−F_ν)dm = L/2−2J(ν)`.
Thus M(K):=sup finite signed atomic I = L/2−2δ. It lies [0,L/2].

To derive magnitude directly, take a Poisson process of oriented cuts with intensity t dm on A (total mean tL). For the induced partition of any finite subset, x_i and x_j share a cell iff no cut separates them, with probability e^{-t|x_i−x_j|}. Therefore
`E_t(ν):=Σ_{ij}q_iq_j e^{-t|x_i−x_j|}=E[Σ_cells (Σ_{x_i in cell}q_i)^2]`.
All terms are nonnegative regardless of signed q. On zero cuts, the cell sum is 1. On exactly one cut (u,s), the sum is F²+(1−F)²=1/2+2(F−1/2)^2. Dropping ≥2-cut contributions gives uniformly in ν
`E_t(ν) ≥ e^{-tL}[1+t(L/2+2J(ν))] ≥ e^{-tL}[1+t(L/2+2δ)]`.
For positive-definite compact metrics the magnitude is the reciprocal of the infimum of E_t among all finite signed atomic mass-one ν. (Finite matrix variational definition and supremum over finite subsets, see Meckes p1.) Consequently Mag(tK)≤e^{tL}/[1+t(L/2+2δ)], giving limsup derivative ≤L/2−2δ=M(K). For each fixed finite ν, Taylor expansion E_t=1−t I(ν)+O_ν(t²) and Mag≥1/E_t give liminf derivative ≥I(ν). Take sup. This proves existence and the exact identity D(K)=M(K) directly in hypermetric normed spaces, consistent with Pendyala general prior. No exchange of sup and differentiation without uniform control.

## Necessity: equality implies ellipsoid

If D(K)=L/2, choose mass-one ν_i with J(ν_i)→0. For j=1,2 define homogeneous projected moment polynomial m_{i,j}(u)=∫(u·x)^j dν_i(x), a linear form for j=1 and a quadratic form for j=2. A Fubini identity valid for signed finite weights gives
`j∫_{a}^{b} s^{j−1}(F_{ν_i}(u,s)−1/2)ds = (a(u)^j+b(u)^j)/2 − m_{i,j}(u)`:
the contribution of point x to ∫j s^{j−1}1_{u·x≤s} ds is b^j−(u·x)^j, including endpoint atoms. Since K is bounded and w uniformly bounded, Cauchy–Schwarz yields convergence in L²(dρ) of the moment polynomials to the continuous endpoint moment functions (a^j+b^j)/2. Each finite-dimensional homogeneous polynomial restriction subspace is closed in L²(dρ); ρ has positive density/full support, so equality of continuous functions almost everywhere is equality everywhere.

For j=1, (a+b)/2=(h_K(u)−h_K(−u))/2 must equal u·c for a fixed center c. Then h_{K−c} even, giving K−c=−(K−c). Translate K and the ν_i by −c; the cut profile changes only by shift in s, so J stays the same. Now a=−h, b=h with h=h_{K−c}>0. For j=2, endpoint moment h(u)^2 must be u^T Q u for a symmetric real Q. Since K−c has interior and center origin, h>0 on the sphere and Q>0. Thus h(u)=sqrt(u^T Q u), exactly the support function of Q^{1/2}B_2^d, so K is an ellipsoid. Contrapositive: every nonellipsoid has δ>0, not merely nonattainment.

## Sufficiency, exact constructive argument (also follows from prior energy theorem)

For 0<r<1 let T_r=cos(r√(-Δ))δ_0 be the distributional solution at time r of the classical wave equation with initial displacement δ_0 and zero initial velocity. Fourier transform convention e^{-i ξ·x} gives \hat T_r(ξ)=cos(r|ξ|). Finite speed of propagation yields support in rB. Take a nonnegative smooth probability mollifier η_r supported in the ball of radius (1−r)/2 and define μ_r=T_r*η_r, a smooth, compactly supported signed density of mass one inside B. Its projection onto any unit line has Fourier transform cos(rτ)\hat η_r(τu); by Fourier uniqueness its projected measure is the positive probability (δ_{−r}+δ_r)/2 convolved with the projected mollifier. Hence its projected CDF lies in [0,1] and equals 1/2 outside the two endpoint strips of length O(1−r) within [−1,1]. Thus ∫(F_{μ_r}−1/2)^2 dm→0 uniformly in u as r→1. For ellipsoid K=c+AB with A invertible, push forward μ_r; projection in direction u scales by |A^Tu|, endpoint strips length O((1−r)|A^Tu|), same conclusion. Each fixed μ_r of finite total variation can be approximated by atomic signed measures of same mass via partitions into small-diameter cells; the distance energy converges by uniform continuity of distance, and I=L/2−2J holds equally for finite signed measures by Fubini, so the infimum among atomic measures is zero. This supplies equality in every dimension. Alternatively invoke Carando–Galicer–Pinasco Thm2.1 p=1, whose formula M_1(AB)=π_1(A) gives V_1(AB)/2 by the spherical expression for the absolutely 1-summing Hilbert-space operator norm. The wave construction makes this exact without needing a norm normalization.

## Quantitative optional central cube witness

From j=1 alone, Cauchy gives δ≥ inf_c∫[(a+b)/2−u·c]^2/w dρ. For an origin-symmetric body j=2 instead gives δ≥inf_Q∫[h²−u^TQ u]^2/(4∫_{−h}^{h}s²ds) dρ = (3/8)inf_Q∫[h²−u^TQ u]^2/h³ dρ. Nonzero for cubes because h_cube(u)=Σ|u_i|, whose square is not quadratic on the sphere (symmetries force Q scalar but h not constant). No explicit numerical constant needed; full strict rigidity.

## Related Work

The general first-variation formula is Pendyala's Theorem 3.1 ([arXiv:2610.13958v1](https://arxiv.org/abs/2610.13958v1)); the non-strict signed-energy bound by projection is due to Finch, Proposition 3.4 and Appendix A.8 ([arXiv:2611.31045v2](https://arxiv.org/abs/2611.31045v2)), also discussed by Roff and Willerton. Ellipsoid energy formulas were already established by Carando, Galicer and Pinasco. On 10 December 2026, Zixuan He, [*A finite moment deficit characterises ellipsoids in magnitude first variation*, Theorems 1–3](https://worldresearchstate.com/research/papers/WRS-P005029/v/1/), proved the full Euclidean equality classification and an explicit quantitative square deficit, extending the criterion to hypermetric norms with full-support generating measures. The rigidity argument above uses the same first- and second-moment compatibility mechanism. Its Poisson-cut proof of the known first-variation formula and the wave-equation approximation of ellipsoid equality give alternative arguments. The subsequent preprint by Keiho Matsumoto, [*A triangle counterexample to Meckes's conjecture on magnitude*](https://hexagonmath.org/2612.12610v1) (first listed 30 December 2026), also proves the Euclidean classification. The present note does not claim first resolution of Meckes's conjecture.
