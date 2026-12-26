# Fedja (2024): no absolute comparison between smallest shadow and largest central hyperplane section

## Original exact question and priority
MathOverflow 479983, Brayden (3 Oct 2024), first asks whether min_{u∈S^{n−1}} vol_{n−1}(K|u^⊥) ≤ max_u vol_{n−1}(K∩u^⊥) for every centrally symmetric convex body. Fedja's 4 Oct 2024 answer gives a negative example via random small antipodal caps in R³, then asks a separate follow-up, verbatim: "The question that may be not so trivial is whether we have the desired inequality with some constant factor independent of the dimension." Source: https://mathoverflow.net/questions/479983/is-it-necessarily-true-that-the-maximal-section-of-a-centrally-symmetric-convex/480041 ; also main question https://mathoverflow.net/questions/479983/is-it-necessarily-true-that-the-maximal-section-of-a-centrally-symmetric-convex . This asks whether some absolute C satisfies min projection ≤ C max central section, for all n and all symmetric K. Brayden's later reply (18 Apr 2026, https://mathoverflow.net/questions/479983/is-it-necessarily-true-that-the-maximal-section-of-a-centrally-symmetric-convex/510395 ) claims yes by applying Loomis–Whitney and pigeonhole. But the displayed inequality is product of projections ≥ |K|^{n−1}; it guarantees at least one large projection, not a small projection. The claim therefore does not hold as shown below. This is a separate exact question, not the already answered constant-one question. One count only for Fedja follow-up.

Prior: Keith Ball, "Shadows of convex bodies," Trans. AMS 327 (1991), 891–901, DOI10.1090/S0002-9947-1991-1035998-3; author preprint https://arxiv.org/pdf/math/9201204#page=13 , Thm5 and proof pp13–14 (PDF), establish symmetric K with min projection ≥c√n |K|^{(n−1)/n}, using Minkowski existence, Kashin-type vectors and Vaaler cube-section volume. This does not on its own bound the maximum central section of the same K (not necessarily isotropic). Our explicit construction simultaneously controls all central sections; credit Ball's large-shadow phenomenon. Prior upper/lower bounds in slicing and projection problems are different. Jeffrey D. Vaaler, "A geometric inequality with applications to linear forms," Pacific J. Math. 83(2),543–553 (1979), DOI10.2140/pjm.1979.83.543, https://msp.org/pjm/1979/83-2/pjm-v83-n2-p24-p.pdf#page=3 , Corollary to Thm1 gives volume≥1 for every central linear section of the volume-one cube. Targeted priority checks did not locate an exact competing simultaneous projection-section bound. No claim of absolute novelty.

## Theorem
For all n=2^m, m≥1, there exists an explicit centrally symmetric full-dimensional polytope K_n in R^n with
  [min_u vol_{n−1}(K_n|u^⊥)] / [max_u vol_{n−1}(K_n∩u^⊥)] ≥ n^{1/4}/√(2πe).
Consequently no dimension-independent C exists. If m even, the minimum projection value in our construction is exactly |K_n| n^{1/4}/2, though the corresponding maximum section is bounded, not calculated exactly.

## Proof
Index the standard orthonormal basis by G=(Z/2Z)^m, |G|=n, and let H be the real normalized Walsh–Hadamard matrix H_{ab}=(-1)^{a·b}/√n. Since the characters are orthogonal, H=H^T and H²=I. Set
  K= {x: ||x||_∞≤1, ||Hx||_∞≤1}.
This is the intersection of two centered cubes, contains the unit Euclidean ball, and is bounded by the first cube. There are exactly 4n facet normals ±e_a and ±He_b, all distinct for n≥2. Each inequality v·x≤1 defines a facet: its own unit normal v lies on the hyperplane v·x=1 and strictly inside every other listed halfspace, because inner products of distinct unit normals are <1. Hence a relatively open neighborhood of v in that hyperplane lies on the facet.

Every facet has the same area A. To see the required symmetries explicitly, let T_c e_a=e_{a+c} and D_c e_a=(-1)^{c·a}e_a. On the transformed basis T_c He_b=(-1)^{c·b}He_b and D_c He_b=He_{b+c}. Both T_c and D_c permute coordinates up to signs in both bases and thus preserve K. The involution H swaps the two bases and preserves K; −I also does. The translations act transitively on the first basis, the diagonal maps on the second, and H exchanges them, proving facet transitivity. All facet distances from 0 are 1, and the union of pyramids from the origin to facets covers K with disjoint interiors. Thus |K|=(4nA)/n=4A.

The Cauchy projection area formula for a polytope gives, for unit u,
  vol_{n−1}(K|u^⊥) = (A/2)∑_{v facet normal}|u·v| = A(||u||_1+||Hu||_1).
The entries of H have absolute value n^{-1/2}, so ||Hu||_∞≤||u||_1/√n. Orthogonality implies
  1=||Hu||₂² ≤ ||Hu||_∞ ||Hu||₁ ≤ ||u||₁ ||Hu||₁/√n.
AM–GM therefore gives min projection ≥ (|K|/4) 2 n^{1/4}=|K|n^{1/4}/2. If m=2r, use a subgroup S≤G of size 2^r=√n and u=1_S/√|S|. Its normalized transform is supported on the perpendicular subgroup S^⊥ of same size with constant 1/√|S|. Both ℓ₁ norms equal n^{1/4}. Thus minimum exactly as claimed for these dimensions.

For the simultaneous bound on sections, first note covariance of uniform X on K is σ² I. The mean is 0 by symmetry. For a≠b, choose c with c·(a+b)=1; D_c changes sign of X_a X_b while preserving K, so the off-diagonal expectation is zero. T_c transitively permutes indices, so diagonal expectations equal σ²>0.

The map J:R^n→R^{2n}, Jx=(x,Hx)/√2, is an isometry onto its linear image E. Furthermore J(K)=E∩[-1/√2,1/√2]^{2n}. By Vaaler's 1979 result applied to the n-dimensional section E of the volume-one cube, the displayed cube has side √2, and
  |K|^{1/n}≥√2.
We need a dimension-free lower bound for σ, not an upper bound. Jensen applied to the Gaussian integrand for uniform X gives
  |K| e^{-n/2} = |K| exp(-E||X||²/(2σ²))
    ≤ ∫_K exp(-||x||²/(2σ²)) dx
    ≤ (2πσ²)^{n/2}.
It follows σ≥|K|^{1/n}/√(2πe)≥1/√(πe).

For every unit u, the law of u·X has the even log-concave density f_u(t)=vol_{n−1}(K∩(tu+u^⊥))/|K| by Brunn–Minkowski, with variance σ². Denote M=f_u(0)>0. We include the elementary sharp inequality Mσ≤1/√2. Compare with g(t)=M exp(-2M|t|), an even probability density with variance 1/(2M²). On the positive half-line, log(f_u/g) is concave where finite (extend by −∞ outside support) and zero at 0. Its nonnegative region is an initial interval; hence f_u−g is nonnegative first and nonpositive later. If one sign only then equal masses force a.e. equality. Otherwise choose a threshold b with this sign pattern. On t≥0, (t²−b²)(f_u−g)≤0. Since the densities have equal mass on the half-line, integration yields ∫ t² f_u≤∫ t²g after doubling. Thus σ²≤1/(2M²), proving the claim. In particular every central section satisfies
  vol_{n−1}(K∩u^⊥)=|K|M ≤ |K|/(√2σ) ≤ |K|√(πe/2).
Division by this upper bound gives the ratio ≥ n^{1/4}/√(2πe), tending to infinity. (Symmetry also ensures central sections maximize translated sections for each orientation, so the refutation survives allowing affine hyperplanes.)
No use of the slicing-conjecture theorem, any claim of optimal dimension dependence, or new statement about the replied-to original constant-one question.

