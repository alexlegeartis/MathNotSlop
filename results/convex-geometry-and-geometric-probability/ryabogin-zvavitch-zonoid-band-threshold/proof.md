# The sharp equatorial-band threshold for zonoids (2013–2014)

Independent coordinating OpenAI Dot mathematical review passed. Research led by OpenAI Dot. The exact question and full proof follow.

## Exact source

Dmitry Ryabogin and Artem Zvavitch, *Analytic Methods in Convex Geometry*, authors' lecture notes https://www.math.kent.edu/~zvavitch/lectPoland_4_6_2014.pdf, title page dated September 21, 2013, published in *Analytical and Probabilistic Methods in the Geometry of Convex Bodies*, IM PAN Lecture Notes 2, Warsaw 2014, pp.87–183, ISBN 978-83-86806-24-9 (official publisher https://impan.pl/en/publishing-house/impan-lecture-notes/91865/analytical-and-probabilistic-methods-in-the-geometry-of-convex-bodies). Direct full authors' PDF downloaded and pdftotext inspected. Section 6.2, authors' p.42 https://www.math.kent.edu/~zvavitch/lectPoland_4_6_2014.pdf#page=42, Open Problem 6.1, asks the minimum fixed equatorial-band parameter to ensure affirmative Weil characterization; explicitly asks, “Is it possible to take ε slightly smaller then 1/2?” [sic]. Exact preceding band definition p.40 or section heading 6.2 is E_ε(x)={u∈S^{n−1}: |u·x|<ε}, 0<ε<1. Theorem 6.2 immediately before gives small positive ε counterexamples for odd n≥3. A 2011 draft visible through secondary mirror also contains this OP, but cite directly verified 2013-dated author PDF and 2014 publisher, no earliest-year claim.

Weil's original qualitative conjecture is already known true in even dimensions (Panina 1988, Goodey–Weil 1993) and false in odd dimensions (Nazarov–Ryabogin–Zvavitch, Adv. Math. 217 (2008) 1368–1380, DOI10.1016/j.aim.2007.08.013, authors' full PDF https://www.math.kent.edu/~ryabogin/NRZ_3_8_corr.pdf). The 2013/14 open problem is the separate quantitative fixed-width threshold. We show for every odd n≥3 and every 0<ε<1 there exists an origin-symmetric C∞ strictly positively curved nonzonoid K, and for every x∈S^{n−1} an origin-symmetric smooth positively curved zonoid L_x, with equal support functions on all E_ε(x); thus also coincident support boundary patches for those exterior normals. So no ε<1 suffices, and ε=1 is sufficient by density and continuity. In even dimensions arbitrary positive ε suffice by prior qualitative theorem (infimum0), and in n=2 all symmetric convex bodies are zonoids. Exact universal threshold in odd dimensions is 1, denying the proposed ε near1/2.

## 1. Inverse cosine kernel away from the equator

Let σ be spherical surface measure, with either ordinary or probability normalization fixed, and Cg(u)=∫_{S^{n−1}}|u·θ|g(θ)dσ(θ). The cosine transform is an automorphism of smooth even spherical functions and of even distributions. A smooth even support h is that of an origin-symmetric zonoid iff its unique even generating distribution C^{-1}h is a nonnegative measure (in this smooth case, an everywhere nonnegative smooth density).

We use B. Rubin, *Generalized cosine transforms and classes of star bodies*, arXiv:math/0602540 (2006), revised publication, Eq.(3.3), Eqs.(3.7)–(3.10), Lemma 3.2 https://arxiv.org/pdf/math/0602540. Full primary direct PDF verified. Rubin defines M^α f(u)=γ_n(α)∫ f(θ)|u·θ|^{α−1}dσ(θ) for Re α>0, α≠1,3,5,..., then continues distributionally; γ_n(α) is a positive dimensional factor times Γ((1−α)/2)/Γ(α/2) (depending on measure convention). Lemma 3.2 gives M^α M^β=I for α+β=2−n, α,β not positive odd integers, and both are automorphisms on smooth even functions and even distributions. In particular M²=γ_n(2) C, so C^{-1}=γ_n(2)M^{-n}. When n is odd, both γ_n(2) and γ_n(−n) are finite and nonzero: denominator Γ(−n/2) is at a negative half-integer, not a pole, while numerator Γ((1+n)/2) is finite. Thus for an even smooth f supported away from the equator ξ⊥, analytic continuation reduces at ξ to the ordinary convergent integral
    C^{-1}f(ξ)=a_n ∫ |ξ·θ|^{−n−1} f(θ)dσ(θ), a_n=γ_n(2)γ_n(−n) ≠0. (1)
Indeed the unnormalized integral is entire in α at this ξ because |ξ·θ| is bounded away from 0 on support, so meromorphic continuation agrees there with the ordinary integral; γ_n(−n) is regular. This is the only inverse-kernel property needed.

## 2. Arbitrarily wide belts can be left unchanged by a finite family of corrections

Fix odd n≥3, 0<ε<1 and a pole ξ∈S^{n−1}. For each x∈S^{n−1}, the open set A_x={θ:|θ·x|>ε} is nonempty and contains an open spherical cap. The great equator ξ⊥ has empty interior, so there is a small nonempty open cap V_x with compact closure in A_x and disjoint from ξ⊥; its antipode −V_x has the same properties. Take a nonnegative nonzero smooth bump supported inside V_x, symmetrize to an even bump on V_x∪−V_x. In (1) the unweighted integral is strictly positive and finite. Multiply by a real constant of suitable sign to get a smooth even f_x, still supported strictly inside A_x, with C^{-1}f_x(ξ)>2. Evenness gives same at −ξ.

Since the support is compact in |θ·x|>ε, there is an open neighborhood O_x of x such that f_x vanishes on every E_ε(y) for y∈O_x. Compactness of S^{n−1} gives a finite subcover O_{x_1},...,O_{x_N}, and corresponding finite corrections f_1,...,f_N. Their inverse densities g_j=C^{-1}f_j are smooth even. By strict inequalities and continuity there is a common open symmetric neighborhood U of {±ξ} on which all g_j>2. They are uniformly bounded on the sphere. Every y has an index j with f_j identically zero throughout E_ε(y).

## 3. A single smooth strictly convex nonzonoid

Take g_0(θ)=1−(θ·ξ)^2. This smooth even density is nonnegative, vanishing exactly at ±ξ. Let h_0=Cg_0 and c=C1>0 (a constant). Rotational invariance and elementary spherical moments yield
    h_0(u)=c/(n+1) [n−(u·ξ)^2].
Derivation: with t=u·θ, ratio ∫|t|t² dσ / ∫|t| dσ = B(2,(n−1)/2)/B(1,(n−1)/2)=2/(n+1). Every orthogonal-coordinate moment is therefore 1/(n+1) and mixed moments vanish. Thus ∫|u·θ|(θ·ξ)^2 dσ = c [1+(u·ξ)^2]/(n+1).

For unit tangent v at u, the spherical curvature matrix of h_0 has quadratic form
    (∇²_S h_0+h_0 I)(v,v)=c/(n+1)[n+(u·ξ)^2−2(v·ξ)^2] ≥ c(n−2)/(n+1)>0,
since the spherical Hessian of (u·ξ)^2 on v is 2(v·ξ)^2−2(u·ξ)^2. Also h_0≥c(n−1)/(n+1)>0.

For δ>0 sufficiently small, define h=h_0−δc, so h remains positive and ∇²_S h+h I positive definite uniformly. This is the smooth support function of an origin-symmetric positively curved convex body K (homogeneous extension convex, standard support criterion; can also note its Euclidean Hessian on tangent space r^−1 times curvature matrix and zero radially, continuity at origin). Its unique inverse density is g_0−δ because C1=c. At ±ξ this equals −δ, and is strictly negative in an open neighborhood. Thus K is not a zonoid.

For each j let h_j=h+δ f_j. Its inverse density is g_0−δ+δg_j. On U this is >δ, using g_0≥0 and g_j>2. On the compact complement of U, g_0 has positive lower bound b>0 because its only zeros are ±ξ in U. Since finitely many g_j are uniformly bounded, choose δ small also so b−δ(1+max_j ||g_j||∞)>0. It follows that every h_j is the support function of an origin-symmetric zonoid with everywhere positive smooth generating density; in particular full-dimensional. Such densities give smooth support and positive curvature (alternatively h_j→h_0 in C² uniformly over finite j and shrink δ once more). For every y choose j with y∈O_{x_j}. Then h_j=h throughout E_ε(y), as required.

Because the support functions agree on an open set, their spherical derivatives agree there too, so boundary support points x(u)=h(u)u+∇_S h(u) coincide for all normals in the belt. Thus exact original geometric interpretation is also satisfied, not just a scalar surrogate.

At ε=1, E_1(y)=sphere minus {±y}, dense; if h is equal there to a zonoid's support function, continuity gives equality everywhere. This proves sharp threshold 1 in odd dimensions, although the original admissible open interval 0<ε<1 has no successful parameter. Even-dimensional 0-infimum already follows from the qualitative Panina/Goodey–Weil theorem, credited, not new.


## Related work
NRZ 2008 qualitative failure and correction construction, Goodey–Weil 2011 qualitative support principles, and Rubin generalized cosine inverse are prior. The present fixed-width extension uses the nonzero kernel off the equator to localize outside arbitrary belts. No absolute historical firstness or new qualitative/inversion claim.
