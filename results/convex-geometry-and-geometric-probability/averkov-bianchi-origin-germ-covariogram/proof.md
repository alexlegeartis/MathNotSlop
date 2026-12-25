# Generic convex bodies are determined by the local covariogram


## Exact source and scope

Gennadiy Averkov and Gabriele Bianchi, “Retrieving convex bodies from restricted covariogram functions,” Advances in Applied Probability 39 (2007), 613–629, DOI 10.1239/aap/1189518630. Earliest arXiv:math/0702892v1, submitted 28 February 2007, p. 5 of PDF, printed p. 5: Theorem 6(II) establishes Baire generic determination by GC({0}) in d=2; immediately afterward they ask:

> “It is an open question whether Part II of the statement can be carried over to convex bodies of higher dimensions.”

[Original preprint, p. 5](https://arxiv.org/pdf/math/0702892v1#page=5). Published primary p. 617 (PDF page 5) Theorem 4(ii) and immediately following text, same question. https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C08433A72AC670F7067143D562CB6E01/S0001867800001968a.pdf/retrieving_convex_bodies_from_restricted_covariogram_functions.pdf#page=5 . GC(X) means exact covariogram equality on an open neighborhood of X. The original is about all convex competitors H and a Baire residual class of first bodies K, not all bodies K or generic pairs. We give an affirmative answer for every d≥3.

Theorem. For every d≥3 there exists a residual subset R of the Hausdorff space of convex bodies in R^d such that, if K∈R, H is any convex body, and g_K and g_H coincide on any neighborhood of zero, then H is a translate of K or −K. Here g_K(x)=vol_d(K∩(K+x)). In fact a dense family of polytopes already has uniqueness from g_K(0) and its directional first and second right-order coefficients alone. The older d=2 assertion is Averkov–Bianchi's own theorem.

## 1. First and second variations

For any convex body K and unit u, fiber integration on lines y+Ru gives g_K(tu)=∫_{u⊥}(l_K(y)−|t|)_+dy, with l_K(y) the chord length (zero off projection). By dominated convergence, the right derivative at zero is −vol_{d−1}(K|u⊥). This is Eq. (2) of the original paper. Thus equal origin germs imply equal brightness and equal volume. By Cauchy's projection formula, brightness is the cosine transform of half the surface area measure; the cosine transform is injective on finite even measures. Consequently the even parts of the surface area measures agree.

For a polytope P with actual facet outer unit normals v_a and support numbers h_a, let V(h)=vol{y: v_a·y≤h_a for all a}. In a neighborhood of its support vector all facets remain present, and V is twice continuously differentiable even when P is nonsimple. This is precisely the volume Hessian result of Ivan Izmestiev, “The Colin de Verdière number and graphs of polytopes,” Israel J. Math. 178 (2010), 427–444, arXiv:0704.0349v3, Theorem 2.4 (PDF pp. 7–8), Lemma 2.3 and Appendix A.3 (PDF p.15): https://arxiv.org/pdf/0704.0349v3#page=7 . In our unit-normal convention, write M for the Hessian (the negative of Izmestiev's matrix). Its gradient is the vector A_a of facet (d−1)-areas and
 M_ab = vol_{d−2}(F_a∩F_b)/sqrt(1−(v_a·v_b)^2) > 0 if facets a,b share a ridge, and 0 otherwise (a≠b, including opposite parallel facets).
 M_aa = −Σ_{b≠a} M_ab(v_a·v_b).
The diagonal formula follows from translation invariance of V(h): M annihilates each vector (v_a·w)_a; take dot product of the a-th row identity with v_a. In particular tr M = −2Σ_{a<b}M_ab(v_a·v_b). These formulas concern actual facet normals, not a possibly redundant H-representation.

For completeness the Hessian entries have an elementary geometric interpretation. The derivative in h_a of V is the area of its facet. Translating that facet's hyperplane back by its normal displacement δ_a, the b-th nonparallel bounding halfspace within the facet moves by (δ_b−δ_a v_a·v_b)/sqrt(1−(v_a·v_b)^2). Only an actual ridge has nonzero first-order (d−2)-area; an inequality meeting a lower-dimensional face contributes zero at first order, as in Izmestiev Lemma 2.3 / Theorem 2.4. Opposite parallel facets have no contribution for sufficiently small displacement. We use the cited C² assertion and thus do not assume simplicity or a fixed combinatorial chamber.

Translate the intersection P∩(P+tx) by −tx/2. It becomes (P−tx/2)∩(P+tx/2), the polytope with support offsets h_a−t|v_a·x|/2 for t≥0. Taylor expansion in the full support-parameter neighborhood gives, for any x∈R^d,
 g_P(tx) = V(P) − (t/2)Σ_a A_a|v_a·x| + (t²/8)Σ_{a,b} M_ab|v_a·x||v_b·x| + o(t²).
The t² coefficient is an even homogeneous piecewise quadratic function of x, not an ordinary Hessian of g at zero. This statement remains true at nonsimple P by Izmestiev.

## 2. Recover unsigned ridge weights from the piecewise quadratic function

Choose P with actual unit facet normals u_1,…,u_m, pairwise nonparallel, every distinct triple linearly independent. Assume that whenever facets i,j share a ridge, u_i·u_j>0. Such polytopes will be shown dense in §4.

Let H be any convex competitor with equal origin germ. The even area measures agree. Since P has one facet direction per unoriented pair (±u_i), its even measure is supported exactly on these pairs, with total pair-mass A_i. Therefore all of H's surface area measure is supported on that finite set, and its total mass in each pair is A_i>0. Minkowski's finite-area-measure existence/uniqueness theorem implies H is a polytope: the discrete balanced surface area measure with full-dimensional support is realized by a polytope uniquely up to translation, and H has that measure. H may have one or both facets at ±u_i. Denote the actual normals by σu_i, σ∈{+,−}; use zero entries for absent orientations. Let M^P and M^H be their volume Hessians. Define the grouped symmetric matrix
 C_ij = Σ_{σ,τ∈{+,−}} M^H_{(i,σ),(j,τ)}.
For i=j, opposite parallel normals are not ridge-adjacent, so C_ii is exactly the sum of the two diagonal entries. The expansion above and equality yield for every x
 Σ_{i,j} D_ij |u_i·x||u_j·x| = 0, where D=C−M^P.

Lemma. If d≥3 and the u_i are pairwise nonparallel with every triple independent, this identity implies D_ij=0 for all i≠j, and Σ_i D_ii=0.
Proof. Fix i. On H_i=u_i^⊥, at any x not lying on another H_j, compare the two one-sided directional derivatives along u_i of the identically zero function. All terms not involving i are differentiable there, and the term D_ii(u_i·x)^2 is differentiable. The jump of the remaining terms is 4Σ_{j≠i}D_ij|u_j·x|. Hence this sum vanishes on the dense complement of the other hyperplanes in H_i and, by continuity, on all of H_i. For any j≠i, the projection w_j=u_j−(u_j·u_i)u_i into H_i is nonzero. Its zero hyperplane inside H_i is distinct from the projected zero hyperplanes of all other k≠i,j because triples u_i,u_j,u_k are independent. Since dim H_i=d−1≥2, select x∈H_i∩H_j avoiding all other H_k, by finite union of proper linear subspaces. Only |w_j·x| has a directional derivative jump there, along w_j. The jump is 2D_ij||w_j||², hence D_ij=0. After all offdiagonal entries have vanished, the remaining identity is x^T[Σ_i D_ii u_i u_i^T]x=0 for all x. The symmetric matrix vanishes, and taking its trace using ||u_i||=1 gives Σ_i D_ii=0. QED.

In particular C_ij=M^P_ij for i≠j; by positivity an H ridge between indices i,j can occur only if P has a ridge there. Also tr M^H=tr C=tr M^P.

## 3. Recover the actual orientation signs via the trace identity

Write c_ij=u_i·u_j. For i≠j with M^P_ij>0, c_ij>0 by construction. The trace formula gives
 0 = tr M^H − tr M^P
   = 2Σ_{i<j} Σ_{σ,τ} (1−στ)c_ij M^H_{(i,σ),(j,τ)}.
Every nonzero summand has c_ij>0 and nonnegative Hessian entry. Thus all terms with στ=−1 vanish. Every ridge adjacency of H connects genuine facets of the same sign relative to the chosen P normals. The ridge adjacency graph of the facets is connected: it is the vertex-edge graph of the polar after translating an interior point to zero. Consequently all actual facet signs of H are +, or all are −. Since its total area mass at every unoriented normal pair equals A_i and P has only the + orientation, the complete surface area measure of H equals S_P or S_{−P}. Minkowski uniqueness gives H=P+a or H=−P+a. Note the trace is essential: the diagonal coefficients themselves need not be uniquely determined by the quadratic form, but their trace is.

The proof of §§1–3 only needed equality of the volume and the first/second directional right-order coefficients, no information about the boundary of the covariogram support or any width data. This stronger dense-polytope assertion is not claimed for arbitrary residual K because second-order coefficients are not generally continuous in K.

## 4. Density of the good polytope family

Approximate any convex body arbitrarily closely by a smooth strictly convex (e.g. C∞ with positive curvature) convex body L using standard smooth approximation of the support function. For each k choose a finite 1/k-net U_k⊂S^{d−1} with no parallel pair and every three vectors independent. Such nets exist by arbitrarily small generic perturbations of finite finer nets, avoiding finitely many proper linear dependence conditions. Let P_k=∩_{u∈U_k}{x:u·x≤h_L(u)}. These are bounded for k sufficiently large; indeed if L⊂RB, any x has some net normal within 1/k of x/||x||, so ||x||≤R/(1−1/(2k²)). Since support constraints approximate all directions, P_k→L in Hausdorff distance (a convergent subsequence of points violating this would lie in every supporting halfspace of L by density and continuity). Each chosen halfspace really defines a facet: its L-contact point has unique outward unit normal u, hence satisfies all other chosen inequalities strictly. Thus a relative ball in its supporting hyperplane lies in P_k.

For all sufficiently large k the adjacent facets have acute normal angle. Otherwise there is a subsequence and two ridge-adjacent normals u_k,v_k with u_k·v_k≤0, and a point p_k of their common ridge. Pass to limits u,v,p along a convergent subsequence, using boundedness and compactness of the sphere. Then p∈L, u·p=h_L(u), v·p=h_L(v), while u·v≤0 implies u≠v. This contradicts the unique outward unit normal at p of the smooth L. In fact maximum angle between any meeting pair tends to zero. Thus the good polytopes of §2 form a dense family in the space of all convex bodies.

## 5. Residual generic determination from dense uniqueness

Use the Hausdorff space X of full-dimensional convex bodies (open subset of the locally compact Hausdorff space of all nonempty compact convex sets; Baire). Normalize potential competitors by translating their centroids to the origin. For integers k,m≥1 define a bad set
 E_{k,m}={K∈X: ∃ convex body H with centroid 0, g_H=g_K on closed ball of radius 1/k, and min(d_H(H,K−g(K)), d_H(H,−(K−g(K))))≥1/m},
where g(K) denotes centroid in this line only, and d_H denotes Hausdorff distance. If H is not a translate or point reflection of K, the centered distance is strictly positive, so all failures of origin-neighborhood determination lie in the countable union of these sets.

Each E_{k,m} is closed in X. Suppose K_j→K∈X and H_j are witnesses. Equal covariograms on the small ball yield equal volumes and all brightnesses by §1. The K_j are uniformly bounded, volumes converge to |K|>0, and their hyperplane-projection volumes have a common upper bound B. Thus H_j have their volumes bounded above and below by positive constants, and every hyperplane projection volume at most B. To show boundedness up to translation explicitly, take a John ellipsoid E_j centered at c_j with semiaxes a_1,…,a_d. E_j⊂H_j⊂c_j+d(E_j−c_j), hence ∏a_i≥v/(κ_d d^d)>0 and ≤V/κ_d. Projection of E_j perpendicular to its i-th axis has volume κ_{d−1}∏_{l≠i}a_l≤B, so every a_i≥v κ_{d−1}/(κ_d d^d B)>0. The product upper bound gives uniform upper bounds on all axes. H_j have uniformly bounded diameters, and because they contain their centroid zero are uniformly contained in a ball. Blaschke compactness yields a subsequence H_j→H. Volume continuity gives |H|=|K|>0, and centroid continuity gives centroid 0. Covariograms converge uniformly under Hausdorff convergence of full-dimensional convex bodies, since indicator L¹ convergence follows from pointwise convergence off the measure-zero boundary and common boundedness; for any z, |g_A(z)−g_B(z)|≤2||1_A−1_B||_1. The exact equality on the fixed small ball survives the limit, as does centered-distance lower bound. Thus K∈E_{k,m}.

Each E_{k,m} has empty interior by density of the good polytopes in §4, since none of them has any such competitor. Being closed, each is nowhere dense. Their complement intersection is residual, and exactly has the desired property. If one uses the larger space of all compact convex sets as in the original article, the empty-interior sets are closed and nowhere dense, so the same residual conclusion holds there after restricting to convex bodies.

## Related Work

Averkov and Bianchi's planar theorem and Goodey–Schneider–Weil's generic whole-covariogram theorem are antecedents. The volume Hessian formula is due to Izmestiev (2010), [arXiv:0704.0349v3](https://arxiv.org/pdf/0704.0349v3#page=7). No earlier exact closure was located in the targeted literature and Left to Solve searches. Priority is provisional. The full result excludes neither nongeneric counterexamples nor cases where only the near-boundary covariogram is known.

## AI Usage

OpenAI Dot developed the argument and screened the literature.

## AI Reviewers

Independent OpenAI Dot review verified the exact original question, Hessian formula, sign recovery, density and Baire compactness. No human peer review or formal verification claimed.

