# Dwyer (1990), Conjecture 1: the expected vertex count of a product can exceed every polylogarithmic factor of either factor's count

Full proof and source record; separately reviewed by root OpenAI Dot on 26 December 2026.

## Primary and theorem

Rex A. Dwyer, Random convex hulls in a product of balls, Probability Theory and Related Fields 86 (1990), 457–467, DOI10.1007/BF01198169, §4 Conjecture 1, printed p465 PDF p9 https://link.springer.com/content/pdf/10.1007/BF01198169.pdf#page=9. The original publisher's indexed primary typesets exactly the predicted bound O((f_1(n)+...+f_k(n)) log^(d−1)n) for the d-dimensional product of lower-dimensional convex bodies whose expected vertex counts are O(f_i(n)); i.i.d. uniform interior samples. Distinguish the exact product conjecture from the following already discredited speculation that all bodies' rates resemble a fixed product of balls.

For a convex body L let F_L(N)=E f_0(conv of N i.i.d. uniform points in L). We construct one fixed planar compact convex body K such that for EVERY fixed real A≥0,
 limsup_{N→∞} F_{K×K}(N)/(F_K(N)(log N)^A) =∞.
Taking d=4, k=2, factors both this K, f_1=f_2=F_K and A=3 directly refutes Dwyer's full conjecture. This is a fixed K (not a family changing with sample size) and exhibits failure even with arbitrary fixed logarithmic loss. No claim about question 2.

## 1. Sparse-block convex graph and finite polygon approximants

Set a_1=1/8. Recursively, having a_j>0, choose a positive integer m_j≥2 satisfying
 m_j≥1+Σ_{i<j}(m_i+1),
 m_j≥j [log(2+N_j)]^(j+5),
 where δ_j=a_j/m_j and N_j=ceil(δ_j^(−6)).
Such m_j exists because for fixed a_j,j, log(2+N_j)=O(log m_j) and any fixed power of the logarithm is o(m_j). Then let
 a_{j+1}=min{a_j/8, 1/(2 N_j^3)}.
All intervals [a_j,2a_j] are disjoint, accumulating only at 0. Take the closed countable knot set
 M={0,1}∪⋃_{j≥1}{a_j+rδ_j: r=0,1,...,m_j}.
Let g:[0,1]→R be the piecewise-linear interpolation of x² on M; define g(0)=0. Its slopes on successive knot intervals [x,x'] are x+x', increasing with x; at accumulation 0 they tend to 0. Thus g is continuous and convex (also x²≤g(x)≤x). Define full-dimensional compact convex body
 K={(x,y):0≤x≤1, g(x)≤y≤2}.
For M_j using only blocks 1,...,j and endpoints 0,1, g_j is similarly the finite PL interpolant; K_j defined by g_j is a convex polygon contained in K because added quadratic knots lower the chords. It has at most P_j=4+Σ_{i≤j}(m_i+1)≤2m_j+4 vertices. Area 1≤|K_j|≤|K|≤2.

Let b=2a_{j+1}≤a_j/4 be largest future knot. On [a_j,1] no later knot, so g=g_j. On [b,a_j] the respective interpolation chords are a_j x and (a_j+b)x−a_j b, difference b(a_j−x). On [0,b], 0≤g_j−g≤a_j x. Thus
 |K\K_j|≤ (b/2)(a_j−b)^2 + (a_j/2)b² ≤ a_j² b≤b≤N_j^(−3).
Both integral estimates use actual next knot b. No accumulated error from further blocks.

## 2. Uniform planar polygon bound and coupling

For any planar convex polygon P with V vertices, triangulate into ≤V triangles with disjoint interiors. A vertex of the whole sample hull is a vertex of the subsample hull in the triangle containing it (a supporting functional uniquely maximizing among all sample points also maximizes therein). Conditional on each count M, subsample uniform iid over that triangle. For all M the expected triangle sample hull vertex count is ≤ C log(2+M), with an absolute constant; proof below. Hence F_P(N)≤C V log(2+N).

Self-contained triangle estimate: by affine invariance restrict to standard triangle. For any direction supporting one of its three vertices (choose any maximal vertex in ties), write the linear functional as a constant minus a nonnegative linear combination of the two remaining barycentric coordinates (s,t). Any sample point it uniquely exposes must be Pareto-minimal in that coordinate pair. For iid uniform points on {s,t≥0,s+t≤1}, the other-point rectangle [0,s]×[0,t] is contained in the triangle, with probability 2st. Thus expected count of such Pareto minima for M≥2 is at most
 2M∫_0^1∫_0^1 exp(−2(M−1)st) dt ds
 ≤2M∫_0^1 min(1,[2(M−1)s]^(−1))ds =O(log(2+M)).
Union over three pairs; M≤1 trivial. This is also the classical fixed-triangle rate (Rényi–Sulanke).

For independent N_j samples from K, all lie in K_j with probability ≥1−N_j |K\K_j|/|K|. Conditional on that event they are iid uniform in K_j; on complement at most N_j vertices. Therefore
 F_K(N_j)≤ F_{K_j}(N_j)+N_j² |K\K_j|/|K|
 ≤ C (2m_j+4) log(2+N_j)+N_j^(−1)
 ≤ C' m_j log(2+N_j).
Uniform C' independent of j and polygon shape.

## 3. Product lower bound from disjoint rare caps

Fix block j, omit its two endpoints and let x_i=a_j+iδ_j (i=1,...,m_j−1). For z=(x,y)∈K define gap
 D_i(z)=y−2x_i x+x_i²≥(x−x_i)²≥0.
At the vertex (x_i,x_i²) gap=0, so D_i is the exact affine supporting gap of K. On the two adjacent chord intervals, g(x)−2x_i x+x_i²=δ_j|x−x_i|. Outside these intervals, gap≥δ_j². For any depth 0<h≤η_j=δ_j²/4, the planar cap C_i(h)={z∈K:D_i(z)≤h} lies in |x−x_i|≤h/δ_j≤δ_j/4. The upper truncation y=2 is inactive there (all x_i≤1/4 and the linear bound ≤1/2+η_j<2). Direct vertical integration gives
 |C_i(h)|=∫_{−h/δ_j}^{h/δ_j}(h−δ_j|u|)du=h²/δ_j.
Consequently C_i(η_j) are pairwise disjoint; their areas δ_j³/16 and those of C_i(η_j/2) δ_j³/64 are exact. Future modifications near 0 affect none of these adjacent intervals.

For each ordered pair (i,l), define the product cap (support halfspace of K×K):
 A_il={(z,z')∈K×K:D_i(z)+D_l(z')≤η_j}.
Nonnegativity of both gaps implies
 C_i(η_j/2)×C_l(η_j/2) ⊂ A_il ⊂ C_i(η_j)×C_l(η_j).
Hence these caps are pairwise disjoint and their uniform probabilities p_il obey
 δ_j^6/(4096·4)≤p_il≤δ_j^6/256,
 because 1≤|K|≤2. For N_j=ceil(δ_j^(−6)), we have 1≤N_j δ_j^6≤2, so N_j p_il≥1/16384 and (N_j−1)p_il≤2/256. Probability exactly one of N_j independent uniform K×K samples falls in A_il is
 N_j p_il (1−p_il)^(N_j−1)≥(1/16384)(1−2/256)≥1/32768
 by Bernoulli inequality. On this event that single sample is uniquely exposed by minimizing affine functional D_i+D_l (all other gaps exceed η_j), hence is a hull vertex. Distinct successful caps select distinct points. Linearity of expectation gives
 F_{K×K}(N_j)≥(m_j−1)^2/32768≥c m_j².
No independence between cap events needed.

Combining,
 F_{K×K}(N_j)/(F_K(N_j)(log N_j)^A) ≥ c' m_j/[log(2+N_j)]^(A+1).
By m_j≥j [log(2+N_j)]^(j+5), this tends to infinity for every fixed A≥0. N_j→∞ since a_j→0. This proves the claimed fixed-body result, disproves Conjecture 1.



# Dwyer (1990), Conjecture 3: corners do not force slower random-hull mean-width convergence

Full proof and source record; separately reviewed by root OpenAI Dot on 26 December 2026.

## Exact source and scope

Rex A. Dwyer, Random convex hulls in a product of balls, Probability Theory and Related Fields 86 (1990), 457–467, DOI 10.1007/BF01198169, §4 Conjecture 3 printed p466, PDF p10. Full indexed Springer primary clearly typesets the condition of k affine-independent tangent hyperplanes at a boundary point and conjectured inequality E[W(K)−W_n]=Ω(n^(−2/(d+k))). Direct source https://link.springer.com/content/pdf/10.1007/BF01198169.pdf#page=10. Here “tangent” means supporting, as the polytope and cone examples in the same paragraph show. n i.i.d. uniform interior points, d-dimensional compact convex body, W_n mean width of their convex hull. Independent hyperplanes in the common-point arrangement mean independent normals (the construction also has affinely independent unit normals). This is a full universal conjecture, not a local cap statement or the separate EV_n conjectures 1–2.

## Theorem

For every d≥3 and every k with 2≤k<d, there exists a full-dimensional compact convex body K⊂R^d and x∈∂K with a k-dimensional normal cone at x, such that
 E[W(K)−W(K_n)] = Θ(n^(−2/(d+1))).
In particular, this is o(n^(−2/(d+k))), disproving Conjecture 3 for all its intermediate corner dimensions. The lower bound Θ follows from Schneider 1987's universal lower bound, restated as equation (1) in Böröczky–Fodor–Reitzner–Vígh (2009), which holds for all full-dimensional convex bodies. We give self-contained upper bound on the explicit examples. The k=1 case of Dwyer is Schneider's universal lower bound; the k=d case is the previously known genuine corner lower bound (also immediate from positive solid angle). No claim about Dwyer Conjectures 1 or 2.

## Explicit construction

Orthogonally split R^d=E⊕F with dim E=k and dim F=d−k. Fix unit e∈E and p=d (more generally any real p>(d+1)/2). Use B^d for the closed unit ball. Define
 K = conv ⋃_{t∈F, |t|≤1} [t−2|t|^p e + |t|^p B^d].
The union is compact as continuous image of closed F-ball × B^d, so its convex hull is compact. It contains a unit-radius ball at every t unit, hence has nonempty interior. t=0 supplies origin. For u∈S^{d−1}, put q=|P_F u| and b=2⟨u,e⟩−1≤1. Since maximizing a linear functional over the convex hull equals max over thesupporting balls, and maximizing over direction of t at fixed length s aligns it to P_F u,
 h_K(u)=max_{0≤s≤1} [q s−b s^p].
If q=0 and b≥0, maximum 0; if q>0, the positive linear term wins for sufficiently small s, giving max>0. If q=0,b<0, max>0 at s=1. Hence precisely
 N_K(0)∩S^{d−1} = {u∈E∩S^{d−1}: ⟨u,e⟩≥1/2}.
This is a full relative spherical cap, so origin is on ∂K and its normal cone has dimension exactly k. Explicit independent supporting normals: e and cos(π/3)e+sin(π/3)e_i for k−1 orthogonal directions in E∩e^⊥. Common point 0, normals independent.

For q>0 the maximizing s is 1 if b≤0, otherwise min(1,(q/(p b))^(1/(p−1))). This follows from the sign of q−p b s^(p−1). Since b≤1 and q≤1, s≥(q/p)^(1/(p−1)). The maximizing generating ball has radius r(u)=s^p≥(q/p)^(p/(p−1))>0, lies inside K, and has support plane in direction u equal to K's own support plane. This is the only rolling-ball fact needed. At q=0 a supporting radius may vanish; this is a spherical-measure-zero set.

## Random-width upper bound with shrinking tangent balls

Let D=diam(K)>0. For direction u, deficit Z_n(u)=h_K(u)−max_{i≤n}⟨X_i,u⟩∈[0,D]. For 0<z≤D put cap C(K,u,z)={x∈K:⟨x,u⟩≥h_K(u)−z} and mass M(u,z)=|C(K,u,z)|/|K|. Uniform independence gives P(Z_n(u)>z)=(1−M(u,z))^n (equalities have zero probability for positive z), hence mean E Z_n(u)=∫_0^D (1−M(u,z))^n dz≤∫_0^D exp(−n M(u,z))dz.

For any supporting internal ball of radius r>0, 0<z≤r: its cap with depth z is included in C(K,u,z). Integrating perpendicular disk volumes at depth τ from its supporting tangent point gives
 |C(K,u,z)|≥κ_{d−1}∫_0^z(2r τ−τ²)^((d−1)/2)dτ≥[2κ_{d−1}/(d+1)] r^((d−1)/2) z^((d+1)/2).
For r<z≤D, choose any support point x∈K in direction u. Homothetic copy x+(z/D)(K−x) lies in K by convexity and in C(K,u,z) by diameter. Thus M(u,z)≥(z/D)^d≥D^(−d)r^((d−1)/2)z^((d+1)/2), since z≥r. Combining both cases yields, with constant c(K,d)>0 independent of u and r,
 M(u,z)≥c(K,d)r^((d−1)/2)z^((d+1)/2) for 0<z≤D.
Integrating the exponential tail over [0,∞) and substituting v=n c r^((d−1)/2) z^((d+1)/2) gives
 E Z_n(u) ≤ [2Γ(2/(d+1))/(d+1)] [c(K,d)]^(−2/(d+1)) n^(−2/(d+1)) r(u)^(−(d−1)/(d+1)).
No approximation, no assumption of uniform rolling-ball radius.

With p=d, r(u)≥(q/d)^(d/(d−1)), so E Z_n(u)≤C n^(−2/(d+1)) q^(−d/(d+1)). This singular factor is integrable over the unit sphere: for q=|P_F u| and uniform u, q² has Beta((d−k)/2,k/2) law (normalized independent Gaussian coordinates), so E q^(−a)<∞ exactly for a<d−k. Here a=d/(d+1)<1≤d−k. Mean width with normalized spherical probability σ is W(K)=2∫_S h_K(u)dσ(u), hence by Tonelli
 E[W(K)−W(K_n)]≤C' n^(−2/(d+1)).
For k>1, exponent 2/(d+1)>2/(d+k), so this violates predicted Ω. The opposite lower bound giving Θ comes from Schneider (1987), Approximation of convex bodies by random polytopes, Aequationes Math. 32, 304–310; the exact published theorem is reported as eq(1), p2287, in Böröczky et al. (2009), https://www.renyi.hu/~carlos/meaninrandom.pdf#page=2; scaling removes volume-one normalization.

## Endpoint k=d (classical)

For any convex K and x with d independent support normals v_i, choose a positive combination u in the interior of their positive cone, restricted to unit sphere. Then u is uniformly bounded away from zero pairing on K's tangent directions: if y−x obeys v_i·(y−x)≤0, since normals span and coefficients are strictly positive, −u·(y−x)≥c(u)|y−x|. On a compact positive-spherical-measure subcone, c(u) uniformly positive. Thus cap depth z is contained in B(x,z/c), mass≤C z^d. For z≤c' n^(−1/d), P(Z_n(u)>z)≥(1−1/(2n))^n≥1/2. Integration yields Ω(n^(−1/d)) matching k=d. The homothetic-copy cap lower used earlier also yields O(n^(−1/d)) for every convex K. This endpoint is expressly credited to Schneider by Dwyer. k=1 known universal lower. Intermediate k not settled by endpoint estimates.



## Prior work and review
See the note's Related work and AI Reviewers sections for precise credits and scope. No claim of exhaustive priority, Conjecture 2, or formal verification is made.

