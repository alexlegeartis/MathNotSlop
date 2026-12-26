# The cube and cross-polytope do not maximize the symmetric Perel'man–Pukhov quotient
The exact original question and the full proof were independently reviewed by a separate root OpenAI Dot on 26 December 2026.

## Original question and exact context
Bernardo González Merino, *On the ratio between successive radii of a symmetric convex body*, Math. Inequal. Appl. 16 (2013), 569–576, DOI10.7153/mia-16-42, printed p.571 immediately after (1.4) https://files.ele-math.com/articles/mia-16-42.pdf#page=3 , explicitly conjectures the regular cube and regular cross-polytope maximize R_{n−i+1}(K)/r_i(K) on origin-symmetric convex bodies, predicting sqrt(i(n−i+1)/n). Definitions 1.1–1.2 printed pp569–570 https://files.ele-math.com/articles/mia-16-42.pdf#page=1 define outer R_i as min circumradius over i-dimensional orthogonal projections, inner r_i as max radius of an i-dimensional Euclidean ball contained in K (allowing all affine centers/subspaces). Not the distinct projection inner radius with tilde. This statement is repeated in author thesis https://fseneca.es/cms/sites/default/files/Tesis_6.pdf#page=52 printed p32. D. Krieg, E. Novak, M. Ullrich, *On the power of adaption and randomization*, Forum Math. Sigma 13 (2025), e152, DOI10.1017/fms.2025.10101, Remark 6.3 printed p17 https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3633856556AFDE5A9942452F04CC5D39/S2050509425101011a.pdf/on_the_power_of_adaption_and_randomization.pdf#page=17 , specifically repeats cube/cross-polytope conjecture for ratio d_n/b_n of Kolmogorov and Bernstein widths of identity on a Hilbert space; also poses distinct nonsymmetric regular-simplex clause. Our 3D i=2 refutes full symmetric universal conjecture and precisely d_1/b_1 in 3D (the 2025 authors' definitions). Do not count repeat separately or claim the nonsymmetric conjecture or full new sharp optimum.

## Theorem
For any 0<s≤1/50, put c=sqrt(1−s²) and define
K_s=conv ±{e_1,e_2,e_3,c e_1+s e_2,c e_2+s e_3,c e_3−s e_1}⊂R^3.
It is an origin-symmetric full-dimensional polytope, all 12 displayed vertices on the unit sphere. Then
(R_2(K_s)/r_2(K_s))² ≥ (4−32s²)/(3−s) > 4/3.
In particular regular octahedron and regular cube are not even local maxima for this quotient. Explicit rational witness s=200/10001 and c=9999/10001 (via tangent-half-angle parameter 1/100); indeed 200/10001<1/50. The lower bound is rational, exceeds 4/3 exactly, not merely numerically.

## Proof
### Centering and polarity
For an origin-symmetric compact L⊂R³, every projection is symmetric. Its minimum circumball may be centered at the origin: for every point z and proposed center a within the ball,
(||z−a||²+||−z−a||²)/2=||z||²+||a||²; thus any radius covering both is at least ||z||. Hence for a projection plane with unit normal u,
R(L;u)=max_{x∈L}||P_{u⊥}x||,
R_2(L)=min_{u∈S²}R(L;u).
The max exists and is continuous in u by compactness, so a minimizing normal exists. For a finite convex hull one may take max over generators by convexity of the norm.

Also any affine plane disk a+r B_E⊂L with E a 2D linear plane, has reflected disk −a+r B_E⊂L. Taking Minkowski average gives r B_E⊂L. Thus only central disks need consideration for r_2. For full-dimensional L symmetric about origin, r B_E⊂L iff for every y∈L° and every x∈r B_E, x·y≤1, i.e. iff r max_{y∈L°}||P_E y||≤1. Maximizing over E yields the exact dual relation r_2(L)=1/R_2(L°). Consequently (R_2/r_2)²=R_2(L)²R_2(L°)².

For Q=[−1,1]^3, R(Q;u)²=3−min_{σ∈{±1}³}(σ·u)². The average over signs of these squared dot products is ||u||²=1, so R_2(Q)²≥2, attained for coordinate normal. For Q°=conv{±e_i}, R(Q°;u)²=1−min_i |u_i|², hence R_2(Q°)²=2/3 (attained for equal absolute coordinates). Polarity proves both regular models have squared quotient 4/3, as also quoted in source.

### Primary outer radius: linear increase
For each u∈S² let m=min of the six absolute dot products of u with the displayed unit generators of K_s. Then R(K_s;u)²=1−m². If m<1/2, m²≤1/4≤(1−s)/(3−s) since s≤1/50. Otherwise all |u_i|≥m≥1/2. The signed directed cycle 1→2→3→1 has signs (+,+,−). The product of sign(u_i) times edge sign times sign(u_j) over its three edges is −1. Thus some directed edge i→j of sign η∈{±1} satisfies η u_i u_j<0. Since c|u_i|≥c/2>s≥s|u_j|, the corresponding tilted generator satisfies
|c u_i+η s u_j|=c|u_i|−s|u_j|≥m.
Therefore |u_i|≥(1+s)m/c and the other two coordinates have absolute value ≥m. Squaring and summing,
1≥ m²[2+((1+s)/c)²]=m²(3−s)/(1−s).
So m²≤(1−s)/(3−s) for every u, proving R_2(K_s)²≥2/(3−s).

### Dual outer radius: quadratic loss at most
L=K_s° is exactly the cube Q intersected with the three symmetric strips |c x_i+η s x_j|≤1 for the signed cyclic edges. Consequently (c+s)^(−1) Q⊂L⊂Q (note c+s≥1). For each axis a, among remaining two indices i,j there is exactly one directed edge, say i→j of sign η. Choose x_a=0,x_i=1,x_j=−η. Then x∈L: included edge yields c−s, other included edge goes to a and yields magnitude c, excluded edge has magnitude s; all ≤1. This x is an exact corner in that coordinate projection with squared norm 2.

Let u be minimizing normal for L. Since L⊂Q, R(L;u)=R_2(L)≤sqrt2. The containment of scaled Q gives R(Q;u)²≤2(c+s)²=2+4cs≤2+4s. Equivalently for every sign vector σ, (σ·u)²≥1−4s. Under the uniform law of σ let X=(σ·u)²−1. E X=0 and X≥−4s, so E|X|=2 E X_-≤8s. For distinct i,j, direct sign orthogonality gives E[X σ_iσ_j]=2u_i u_j. Hence |u_i u_j|≤4s. Pick a maximizing |u_a|≥1/√3. For q=∑_{j≠a}|u_j| we have q≤8√3 s≤8√3/50<1/2<|u_a|. One can choose σ such that |σ·u|=|u_a|−q, and this is at most 1−q. Therefore R(Q;u)²≥3−(1−q)²=2+2q−q²≥2+q. Combining bounds yields q≤4s. The exact coordinate-plane corner x of L constructed for a satisfies |u·x|≤q and ||x||²=2, so
R_2(L)²=R(L;u)²≥||P_{u⊥}x||²=2−(u·x)²≥2−16s².
By polarity,
(R_2(K_s)/r_2(K_s))²≥ 2(2−16s²)/(3−s)=(4−32s²)/(3−s).
This exceeds 4/3 exactly iff 4s>96s², which holds for 0<s≤1/50<1/24.

Finally K_s→Q° and K_s°→Q as s→0, thus these models fail local maximality as claimed (duality preserves product quotient in n=3,i=2). Strict inequality persists under Hausdorff convergence of symmetric convex bodies containing a fixed ball, since projections and their radii vary uniformly; polarity continuous in that domain. Therefore smooth positive-curvature centrally symmetric examples follow by common rotational smoothing of support and adding small ball, if desired; no extra problem count. 2025 width translation: for identity on R³, their d_1 is min over lines of max distance to the line, exactly R_2 in symmetric case, and by §3 Bernstein definition b_1 is largest two-dimensional Hilbert disk, exactly r_2. All quantities are their intended ones, not another width.



## Every dimension n≥3 at i=2 and i=n−1 (2026-12-26 09:31 UTC)
The same mechanism works in every n≥3. Let K_s be the convex hull of ±e_i and ±(c e_i+s e_{i+1}) for i<n and ±(c e_n−s e_1), c=√(1−s²). Assume 0<s≤1/[64(n−1)n²]. As before let L=K_s°. This gives full-dimensional centrally symmetric examples with
(R_{n−1}(K_s)/r_2(K_s))² > 2(n−1)/n,
and the same for R_2(L)/r_{n−1}(L) by polarity. Indeed the centering and duality proof above holds for all dimensions and indices, yielding r_i(K)=1/R_i(K°).

Primary: a hyperplane projection normal u has radius²=1−m² where m is the least absolute dot with the 2n unit generators. If m≥1/(2√n), the signed cycle has product −1, so at one edge its two contributions oppose; c|u_i|≥c/(2√n)>s|u_j| by tiny s. Thus one coordinate ≥(1+s)m/c and the other n−1 coordinates ≥m. It follows 1≥m²[(n−1)+(1+s)/(1−s)] =m²[n−(n−2)s]/(1−s). If m<1/(2√n) the same final bound holds, since (1−s)/(n−(n−2)s)≥(1−s)/n>1/(4n). Consequently
R_{n−1}(K_s)² ≥ A_s = [n−1−(n−3)s]/[n−(n−2)s] = (n−1)/n+2s/[n(n−(n−2)s)].

Dual: L is between Q/(c+s) and Q for Q=[−1,1]^n. For any two coordinate indices i,j, L contains an exact corner x supported on these coordinates with x_i,x_j=±1: at most one directed cyclic edge has both endpoints in the chosen pair (n≥3), so choose the signs to oppose that edge if present; remaining strips have magnitudes c, s, or 0. For rank-2 orthogonal projector P attaining minimum R_2(L) (compact Grassmannian and continuous radius), R_2(L)²≤R_2(Q)²=2. Here the cube equality follows from averaging σᵀPσ over signs (mean tr P=2, all coordinate projections attain2). Thus every σ∈{±1}^n satisfies σᵀPσ≤2(c+s)²=2+4cs≤2+4s. The centered random variable X=σᵀPσ−2 has mean zero and X≤4s, hence E|X|≤8s. Sign orthogonality E[Xσ_iσ_j]=2P_ij yields |P_ij|≤4s, i≠j.

Write p_i=P_ii. Because P²=P, p_i(1−p_i)=∑_{j≠i}P_ij²≤16(n−1)s²; hence each p_i is within ε=32(n−1)s² of either 0 or 1. Since ∑p_i=2 and nε<1, exactly two of them are near1. Take the coordinate corner x∈L supported on those two indices. The positive semidefinite matrix I−P has the relevant diagonals ≤ε and hence the relevant off-diagonal absolute value ≤ε by Cauchy–Schwarz. Therefore xᵀ(I−P)x≤4ε, so R_2(L)²≥xᵀP x≥2−128(n−1)s².

Since A_s≤1 and A_s−(n−1)/n≥2s/n², the squared product quotient exceeds 2(n−1)/n by at least 4s/n²−128(n−1)s²≥2s/n²>0. For regular cube and cross-polytope the squared quotient at i=2 is 2(n−1)/n: the cube R_2²=2 as above, and the cross-polytope R_{n−1}²=(n−1)/n by maximizing min |u_i|, then use polarity. Likewise i=n−1. As s→0 the primary converges to regular cross-polytope, dual to regular cube; the quotient for either index is unchanged on taking polar and exchanging i with n−i+1. The cross-polytope fails local maximality at i=2, and the cube fails local maximality at i=n−1. Both fail global maximality at both indices. This does not classify intermediate indices or the actual sharp maxima, and is one shared mechanism for the same original negative conjecture.

**Scope precision of all-d local statement:** For n>3, this specific family proves the regular cross-polytope is not a local maximizer at i=2, and its polar counterpart proves the regular cube is not a local maximizer at i=n−1. Since the regular models have the same quotient at either complementary index, they both fail *global* maximization at both indices. We do not assert local nonmaximality of the cube at i=2 or cross-polytope at i=n−1 when n>3 from this argument. In n=3 the complementary indices coincide and both local statements follow. This supersedes the last sentence of the preceding optional extension insofar as it might be read more broadly.


See the note's Related work and AI Reviewers sections for precise credits and review; no firstness claim.

