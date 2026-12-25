# Sharp dimension-dependent exponent in Figalli–Kim–McCann's supporting-plane estimate

Freeze 2026-12-25 ~04:45 UTC; geometry I geom25-084; key figalli-kim-mccann-2011-remark1.2-sharp-supporting-plane-estimate. Complete proof, independent root audit passed.

## Primary exact question, priority

Alessio Figalli, Young-Heon Kim, Robert J. McCann, "On supporting hyperplanes to convex bodies", arXiv:1107.1016v1 (6 July 2011), https://arxiv.org/pdf/1107.1016v1#page=2 . Methods and Applications of Analysis 20(3) (2013), 261–272, DOI https://doi.org/10.4310/MAA.2013.v20.n3.a3 ; authors' full final copy https://cvgmt.sns.it/media/doc/paper/2167/convex_final-maa.pdf#page=2 . Direct primary Thm1.1 and Remark1.2 p2: a well-centered convex body S has centered ellipsoid E with E⊂S⊂nE, and for y∈(1−s)∂S, 0≤s≤s0<1, there exists supporting hyperplane P with
 dist(y,P) ≤ c(n,s0) s^(1/2^(n−1)) diam(P_perp∩S),
where P_perp is the line orthogonal to P passing through origin (not the whole projected width!). The constant is c(n,s0)=n^(3/2)(n−1/2)((1+s0^(1/2^n))/(1−s0^(1/2^n)))^(n−1). Exact concluding clause of Remark 1.2 (19 words): “we have not investigated sharpness of c(n,s_0) or of the power 2^{1−n} in higher dimensions.” In dimension1 the authors already identify equality. This note resolves the sharp exponent (all dimensions) and the yes/no sharpness of their printed constant (not exact best constant for the new exponent). It does not assert optimal regularity exponents for the transport PDE itself. Original concern appears both preprint and journal.

Prior targeted search exact title, arXiv ID, DOI, author pair and sharpness/improved exponent and “1/n”, including AIRR site, did not locate an earlier sharp result. Citing literature on Aleksandrov estimates and transport Hölder regularity is distinct (the geometric estimate's Euclidean ambient orthogonality is key). Official LTS complete export 86,506 rows SHA256 37219acc23fcdcad9ecc8079f1735f4a5eea9ace87c851bc10471cc947a2bb2e no exact match. Current MathNotSlop raw main README 668752 B SHA256 383b48f16c7a2c585af6878cd7b8777afb51b8b78a6965452feccf22a9d1f239 title/arXiv/DOI/author pair no match; geometry ledger no prior. These are targeted checks, not proof of historical firstness.

## Theorem

For each n≥2 define 
 C_n=(n/2)(1+2√(n−1)) n^(1/(2n)).
For every well-centered S and y∈(1−s)∂S, 0≤s<1,
 inf_{P supporting S} dist(y,P)/diam(P_perp∩S) ≤ C_n s^(1/n).
Conversely for each n≥2 and each sufficiently small s>0 there is an explicit centrally symmetric well-centered S_s and y_s∈(1−s)∂S_s for which this infimum is ≥ c_n s^(1/n), with c_n>0 depending only on n. Therefore the best possible uniform power is exactly 1/n: any greater power fails as s→0 for fixed n. In n=2 the printed exponent 1/2 is sharp; in n≥3 the printed exponent 2^(1−n) is strictly improvable. For all n≥2 the printed constant c(n,s0) is nonsharp even while retaining the old exponent; in n=1 exact ratio min is s/2, as already observed by FKM.

## Proof: exact normalized ratio

Rotate orthonormal ambient coordinates to align the axes of E, write E=A B with positive diagonal A, B the Euclidean unit ball, and S=A K. Then B⊂K⊂nB. Write p=A^{-1}y/(1−s)∈∂K (for s=0 same interpretation) and z=(1−s)p. Let D=A^{-2}. For any nonzero w ∈ R^n, the support plane of S with normal A^{-1}w is
 P(w)={x:⟨A^{-1}w,x⟩=h_K(w)}.
Every supporting hyperplane arises this way (positive scaling of w irrelevant), because A invertible. Define δ(w)=h_K(w)−⟨z,w⟩≥0. Then dist(y,P(w))=δ(w)/|A^{-1}w|. Points of P(w)_perp on origin line have form r A^{-1}w, and membership in E is |r| |D w|≤1. Thus its central chord in E has length 2|A^{-1}w|/|D w|. S between E and nE yields
 δ(w)|D w|/(2n w^T D w) ≤ R(w):=dist(y,P(w))/diam(P(w)_perp∩S) ≤ δ(w)|D w|/(2 w^T D w). (1)
If we know K⊂aB, replace n in lower bound by a. This calculation precisely preserves the original ambient Euclidean orthogonality; it does not assume affine invariance.

## Universal upper via truncation

For s=0 choose plane at y, as trivial. For 0<s<1 choose unit v exposing p: h_K(v)=⟨p,v⟩≤n. Reorder principal axes so w_1=|v_1|≥...≥w_n=|v_n|; w_1≥1/√n. Let v^{[j]} truncate v after coordinate j; set w_{n+1}=0. For every j with w_j>0, h_K is n-Lipschitz, |z|≤n, so
 δ(v^{[j]}) ≤ δ(v)+2n|v−v^{[j]}| ≤ n s+2n√(n−1) w_{j+1},
using j≥1. On its support coordinates |v_i|≥w_j, hence
 (v^{[j]})^T D v^{[j]}≥ w_j∑_{i≤j} D_i |v_i| ≥ w_j|D v^{[j]}|.
By (1) its ratio is ≤ n(s+2√(n−1) w_{j+1})/(2w_j). (2)

If s≤w_1, take m=max{i:w_i≥s}. For j≤m let r_j=max(s,w_{j+1})/w_j. Product r_1…r_m = s/w_1=:ρ≤1, so some j satisfies 
 r_j≤ρ^(1/m) ≤ρ^(1/n)≤ n^(1/(2n)) s^(1/n).
Then (2) gives C_n s^(1/n). If s>w_1≥1/√n, choose a coordinate unit w=e_1 normal; δ(e_1)≤2n and |D e_1|/(e_1^T D e_1)=1, so R≤n≤C_n s^(1/n) because s^(1/n)>n^(−1/(2n)) and (1+2√(n−1))/2≥1. This covers all s including large s near1. No limit/compactness of ellipsoid condition numbers invoked.

## Sharp lower: an oblique flat cylinder under hierarchical scaling

Let 0<t≤1/2 and s=t^n, put A=diag(1,t,...,t^(n−1)), D_i=t^(−2(i−1)), v_i=t^(i−1)/N with N=(∑_{i=1}^n t^(2i−2))^(1/2)≤2. Unit v; define
 K=[−1,1]v + (B∩v_perp), the solid circular cylinder with axial half-height1 and base radius1 orthogonal to v.
Then B⊂K⊂√2 B⊂nB, v∈∂K (center of positive endcap), S=A K and y=(1−s)A v are admissible and S is centrally symmetric. Let w any unit vector (support planes indexed by all such w); let a=⟨w,v⟩ and d=|w−v|. Its support deficiency at z=(1−s)v is exactly
 δ(w)=|a|−(1−s)a+√(1−a²).
This is ≥ s and ≥ d/2. For a≥0 use a+√(1−a²)≥1 and √(1−a²)=d√((1+a)/2)≥d/√2. For a≤0, δ≥|a|+√(1−a²)≥1≥max(s,d/2) (since d≤2).
We show R(w)≥ c_n t uniformly over *all* unit w, not just candidate coordinate normals. Use (1) with n replaced by √2, and w^TDw≤|Dw| for unit w.

If d≥1/4, then δ≥1/8 so R≥1/(16√2)≥c_n t. Otherwise let j be largest index with t^(j−1)≥4d (j=n if d=0). It exists and t^(j−1)>0. Since N≤2,
 |w_j|≥v_j−d≥t^(j−1)/4,
 and |Dw|≥ D_j|w_j|≥ (1/4)t^(−j+1).
For i≤j, |w_i|≤v_i+d≤(5/4)t^(i−1), so
 (∑_{i≤j} D_i w_i²)/|Dw| ≤ (25n/4)t^(j−1).
For i>j, |w_i|≤t^j+d≤(t+1/4)t^(j−1)≤(3/4)t^(j−1) (t≤1/2). Therefore, by Cauchy–Schwarz,
 (∑_{i>j} D_i w_i²)/|Dw| ≤ (3/4)t^(j−1)(∑_{i>j}D_i|w_i|)/|Dw| ≤(3√n/4)t^(j−1).
Let M_n=(25n+3√n)/4. It follows w^TDw/|Dw|≤ M_n t^(j−1). If j<n, maximality gives t^j<4d, whence δ≥d/2>t^j/8. If j=n, δ≥s=t^n. Thus always δ/t^(j−1)≥t/8. Substitution in (1) yields R(w)≥t/(16√2 M_n). The same choice c_n=1/(16√2 M_n) works in the prior d≥1/4 case since t≤1/2 and M_n>1. All directions checked. Since s=t^n, any exponent α>1/n with a uniform constant is impossible. Dependence of S on s is permitted and necessary for the original uniform estimate over all well-centered convex bodies.

## Printed constant and n=1

For n≥2, 1/n≥2^(1−n), strict n≥3. As s∈[0,1), C_n s^(1/n)≤C_n s^(2^(1−n)). Also C_n<n^(3/2)(n−1/2)≤c(n,s0): n=2 gives C_2=3·2^(1/4)<3√2; n≥3 divide C_n by n^(3/2), use n^(1/(2n))≤√2 and (1+2√(n−1))/(2√n)≤1+1/(2√3), whose product<2.5≤n−1/2. Thus the authors' constant is strictly nonoptimal for all dimensions n≥2 even for their original exponent. In n=1 well-centered means S=E a centered interval (nE=E), and distance to nearer endpoint divided by whole interval length exactly s/2.
This explicitly answers both yes/no sharpness claims and gives best exponent; it does not compute the optimal prefactor at exponent1/n.

## Significance and AI

Entire original Remark1.2 sharpness question addressed. Original paper is linked to the Monge–Ampère optimal transport regularity theorem; this result improves exponential dimension-dependence of the elementary geometric exponent to the exact polynomial scale. Suggested ★4, subject independent priority check. Original 2011 preprint/2013 journal. AI Usage OpenAI Dot research/proof; independent root review passed. No public firstness claim, no new transport regularity theorem.


## AI Usage

OpenAI Dot developed the truncation upper bound, oblique-cylinder sharpness construction and source screening.

## AI Reviewers

Separate OpenAI Dot review checked the exact primary statement, ambient orthogonality, all-normal lower bound and comparison of constants. No human or formal verification claimed.
