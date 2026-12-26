# Sharp exponent for uniform smooth Minkowski stability

**Status, 26 December 2026:** complete proof, independent root mathematical review passed. One exact historical open exponent question, smooth uniform-density scope. No Git/publication. No claim to improve Diskant's upper estimate or to solve a new general-measure version.

## Original question and verified sources

V. I. Diskant, *On the question of the order of the stability function in Minkowski's problem* (Russian), Ukrain. Geom. Sb. 22 (1979), 45–47. Bibliographic metadata verified in Schneider second-edition reference [506], https://www.cambridge.org/core/books/convex-bodies-the-brunnminkowski-theory/400F6173EE613859F144E9598DDD8BDF. Original Russian full text not obtained. Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge 1993, §7.2 Notes 1, printed p.407, DOI 10.1017/CBO9780511526282, https://djvu.online/file/1bwpaWGe418FE lines 18155–59, records Diskant's improved upper exponent 1/(n−1) for bodies with continuous radii of curvature and |s_(n−1)(K,u)−s_(n−1)(L,u)|<epsilon uniformly on the sphere and immediately says: “The optimal exponent is unknown.” This is directly verifiable as the exact question, not an inference that a broader metric stability theorem was unknown forever.

Daniel Hug, *Measures, curvatures and currents in convex geometry*, Habilitation, Universität Freiburg, December 1999, printed p.50 §1.8, DOI 10.6094/UNIFR/167349, https://doi.org/10.6094/UNIFR/167349 ; full indexed manuscript mirror https://www.scribd.com/document/774835414/Curvature-Measure lines 2458–64. Hug explicitly discusses the optimality of Diskant's exponent under the stronger hypothesis on C² support functions; his Theorem 1.53 proves the exponent optimal for a larger class in the total-variation metric via a cube-vertex truncation, not for the smooth uniform-density class. He attributes the C² result to Diskant 1979 and 1989. Schneider second edition, printed p.486 Note1 §8.5, DOI 10.1017/CBO9781139003858, https://www.scribd.com/document/1038707161/Convex-Bodies lines 25335–46, likewise distinguishes the 1979 uniform curvature-density assumption from Hug–Schneider 2002 total-variation estimates for singular parts containing only atoms. The latter class includes smooth bodies, but a sharp example in the larger class does not settle optimality in its subclass in the stronger metric.

Our answer concerns the precisely stated **uniform absolute** difference of surface-area densities, with geometric in-/circumradius bounds only. Constants are not permitted to depend on a fixed positive lower bound for individual curvature radii across the family; the original estimates do not require such a bound. We actually prove optimality within centered C∞ bodies of everywhere positive Gaussian curvature, even with arbitrary fixed 0<r<R radius bounds.

## Theorem

Fix n≥2 and arbitrary 0<r<R. There exist constants c>0, C<∞ and one-parameter families of origin-symmetric C∞ strictly convex positively curved bodies K_t,L_t with rB⊂K_t,L_t⊂RB for t↓0, such that

    inf_{x∈R^n} d_H(K_t,L_t+x)= c t,
    c' t^{n−1} ≤ ||s_(n−1)(K_t,·)−s_(n−1)(L_t,·)||_∞ ≤ C t^{n−1}

for c'>0. In particular no exponent α>1/(n−1) can hold in a uniform inverse stability bound depending only on n,r,R, no matter how small the density error is. Diskant's known estimate supplies the matching upper exponent. If one uses a strict inequality with tolerance epsilon, take epsilon=2C t^{n−1}.

## Proof

Write S=S^{n−1}. For a C² function h on S let A_h=∇²_S h+h I on each tangent space. A C² support function has A_h positive semidefinite, and conversely positive semidefiniteness makes its degree-one homogeneous extension convex (its ambient Hessian on R^n\{0} is |x|^{-1}A_h on the tangent complement, zero in the radial direction; on lines through 0 positivity follows when h(u)+h(−u)≥0, as holds in our construction). If A_h is positive definite, a smooth support h parametrizes a strictly convex smooth hypersurface via x(u)=h(u)u+∇_S h(u), whose differential in spherical tangent coordinates is A_h. Hence the density of S_(n−1) with respect to spherical area is s_(n−1)=det A_h.

Choose b with r<b<R and a finite centrally symmetric set of vertices on bS whose convex hull P contains a ball of radius a>r. To construct one, take a finite sufficiently fine spherical net and its negatives; then h_P(u)≥b cos δ>r uniformly, while h_P≤b. In particular P is full-dimensional. Choose a vertex v and an open cap U with compact closure within the interior of its spherical normal cone. There h_P(u)=v·u. Choose a nonnegative C∞ probability density η on SO(n) supported in a sufficiently small neighborhood of the identity so that Q^{-1}(cl U) stays in this cone for Q in the support. Let

    h_0(u)=∫_{SO(n)} h_P(Q^{-1}u) η(Q) dQ.

It is a support function (integral of support functions, equivalently positive homogeneous convex extension), centrally symmetric, and a≤h_0≤b. It is C∞: for a small rotation T, h_0(Tu)=∫ h_P(Q^{-1}u)η(TQ)dQ by left Haar invariance. Every derivative in rotation coordinates differentiates only the smooth kernel, uniformly bounded on the compact group. Local smooth sections of the transitive SO(n) action now give smoothness in u (also n=2). Positive semidefiniteness A_{h_0} follows by convexity. On U,

    h_0(u)= (∫ Qv η(Q)dQ)·u,

so A_{h_0}(u)=0, since the spherical Hessian of a linear restriction equals minus that restriction times the metric. Evenness gives the same on −U; choose U small enough to be disjoint from −U.

Choose a nonzero even C∞ bump φ≥0 on S supported compactly inside U∪−U, equal to a positive constant c0 on a smaller cap and its antipode. Scale it by a fixed small positive number so that ||A_φ||_op≤1/2 everywhere and ||φ||_∞≤1/2; the unscaled bump is fixed and smooth on compact S. Let

    h_K = h_0+t,
    h_L = h_0+t+t φ.

For t>0, A_K=A_{h_0}+tI≥tI and A_L=A_K+tA_φ≥tI/2. Thus h_K,h_L are C∞ support functions with positive curvature radii. By a≤h_0≤b, for sufficiently small t, the support inequalities give rB⊂K_t,L_t⊂RB. Bodies are origin symmetric.

Outside U∪−U the two curvature radius matrices agree. On U∪−U,

    A_K=tI,                 A_L=t(I+A_φ),
    s_(n−1)(K_t,u)=t^{n−1},
    s_(n−1)(L_t,u)=t^{n−1} det(I+A_φ(u)).

All eigenvalues of I+A_φ lie in [1/2,3/2], so the uniform error is at most C_n t^{n−1} for C_n=max(1−2^{−(n−1)},(3/2)^{n−1}−1). On a plateau of φ=c0>0, A_φ=c0I and the error is exactly [(1+c0)^{n−1}−1] t^{n−1}. In fact the whole smooth density difference is t^{n−1} times a fixed smooth function supported in U∪−U, so the same order upper estimate holds for every fixed C^k norm, with constants dependent on the fixed bump. No lower bound on curvature across t is imposed.

The translation-invariant Hausdorff metric equals the infimum of uniform support differences after adding a linear function x·u. At any u, the values of tφ(u)−x·u and tφ(−u)+x·u have mean tφ(u). Therefore their maximal absolute value is ≥tφ(u). Taking a maximizing u and then infimum over x yields at least t||φ||∞, while x=0 attains it. This proves the claimed exact distance and density error.

If a stability estimate inf_x d_H≤C'||s_K−s_L||∞^α held with fixed α>1/(n−1) and geometric constants, then t||φ||∞≤C'C_n^α t^{(n−1)α}; dividing by t and letting t↓0 is impossible. The same argument for n=2 gives the linear exponent. Together with the already known Diskant upper bound this settles the optimal exponent under the continuous-curvature-radii and uniform-density condition.

## Prior and scope

- Volkov 1963 and Diskant 1972 earlier broader estimates; Diskant 1979 matching 1/(n−1) upper bound for the strong smooth hypothesis. No novelty claim for the upper estimate.
- Hug 1999 Theorem 1.53 and Hug–Schneider, *Stability results involving surface area measures of convex bodies*, Rend. Circ. Mat. Palermo (2), Suppl. 70 (2002), vol. II, pp.21–51, prove sharp total-variation bound for a wider class of bodies. Their accessible habilitation p.50 supplies only cube-vertex-truncation sharpness, and explicitly distinguishes Diskant's narrower question. The complete 2002 article was not accessible (KIT links timed out or redirected; metadata confirmed). It is not asserted that no such example appears there, only that no direct example was located.
- Böröczky–Machado–Ramos 2026, *Quantitative stability for Minkowski's problem*, arXiv:2603.17726v3, https://arxiv.org/pdf/2603.17726v3, Example3.4 uses cube-vertex truncation to obtain sharpness in a dual-convex metric, not smooth uniform curvature-density sharpness. Sibling verified full Example3.4, no smooth construction. This is general-metric prior, not our new result.
- Priority sibling actual current main 895519 bytes hash deadf26520, official unfiltered LTS94369 hash01349e0605, direct TT catalogue119218, VibeMathed6459076, EulerSolve690220, Luminary308919, Davis867971, direct ProbXiv Diskant zero; all exact source and topic matches zero. Indexed modern/aiXiv/Zenodo searches no matching smooth uniform-density sharpness. Plectis latest call timed out; earlier snapshot no match. Original 1979 full text and 2002 full text not available, disclose. No absolute novelty guarantee.
- This is the one smooth sharp-exponent question (1979 antecedent, exact 1993 verified wording and 1999 explicit clarification). No separate claim for stronger fixed pointwise lower curvature bounds. No separate broader metric result or stability exponent claim.
- AI Usage: independent proof developed by OpenAI Dot subagent, no human verification or Lean claim. Independent priority checked by separate Dot agent. Root mathematical audit PASS, 26 December 2026, 23:38 UTC.

Stable original key diskant-1979-schneider-1993-optimal-smooth-minkowski-stability-exponent; attempt convex-astra-2026-12-26-part4:12.
