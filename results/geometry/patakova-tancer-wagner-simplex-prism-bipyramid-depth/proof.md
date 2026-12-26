# Proof summary

1. Remark 6, arXiv v1 PDF p2 https://arxiv.org/pdf/2003.13536v1#page=2 , published p62:3 https://drops.dagstuhl.de/storage/00lipics/lipics-vol164-socg2020/LIPIcs.SoCG.2020.62/LIPIcs.SoCG.2020.62.pdf#page=3 : explicit belief that the regular (n−1)-simplex times interval has exactly n depth-realizing hyperplanes through deepest point. Natural dimension n≥3 (the source discusses higher-dimensional generalization of n=3 result; literal n=2 rectangle is symmetric and all central planes attain depth, so cannot say n=2). Source already proves n=3 and cites Kynčl–Valtr unpublished stronger separate existence of examples with only three minimizing cuts in all higher dimensions. Neither that other existence nor their original broader old question is claimed new. We prove the full claimed family, and a stronger product halfspace-depth theorem.

2. Section 5, arXiv v1 p16 https://arxiv.org/pdf/2003.13536v1#page=16 , conference p62:7 https://drops.dagstuhl.de/storage/00lipics/lipics-vol164-socg2020/LIPIcs.SoCG.2020.62/LIPIcs.SoCG.2020.62.pdf#page=7 : authors explicitly conjecture exactly four barycentric hyperplanes for regular triangular bipyramid through its center, base plane and three vertical planes intersecting the triangle in its depth-realizing chords. This is a separate exact geometric family, not the general Grünbaum–Loewner centroid count (now known negative, see below). No claim on their Question 1 about a possibly different point with n+1 barycentric sections for arbitrary bodies in n≥4.

Stable original keys: patakova-tancer-wagner-2020-remark6-simplex-prism-depth-cuts; patakova-tancer-wagner-2020-section5-triangular-bipyramid-four-barycentric-planes. Shared proof group patakova-tancer-wagner-depth-plane-counts (two mechanisms grouped by same source).

## Theorem A: sharp product halfspace inequality and prism counts

For any centered full-dimensional compact convex body A⊂R^d, d≥2, and any centered origin-symmetric convex body B⊂R^k, k≥1, the centroid (0,0) of A×B has Tukey depth at least τ_d=(d/(d+1))^d. For every nonzero linear functional (u,v) with v≠0, each halfspace through zero has mass strictly greater than τ_d. If A is any d-simplex centered at zero, depth is exactly τ_d, attained at exactly d+1 unoriented hyperplanes, namely apex-cap planes parallel to the simplex facets, times R^k. In this case the centroid is the unique deepest point. For k=1 this proves PTW Remark 6 in all n=d+1≥3, with explicit depth.

Proof. First fix t>0 and let U_t be uniform on [−t,t]. For every compactly supported 1/d-concave real probability μ of mean≥0, independent Z∼μ,
 P(Z+U_t≥0)>τ_d.
Here 1/d-concavity is the measure notion (not density exponent). To prove, for fixed compact interval containing the support apply Fradelizi–Guédon, *The Extreme Points of Subsets of s-Concave Probabilities and a Geometric Localization Theorem*, DCG 31 (2004) 327–335 DOI 10.1007/s00454-003-2868-y, Theorems 1–2, printed p330, exact author-hosted PDF indexed fully https://perso.math.u-pem.fr/fradelizi.matthieu/pdf/localizationDCG.pdf#page=4 . Their one-constraint localization states that the maximum of a convex weak-* upper semicontinuous functional over s-concave probabilities on a compact convex carrier with one upper semicontinuous integral constraint ≥0 is attained either at a Dirac satisfying the constraint or at an s-affine probability on a segment with the constraint integral zero, for s≤1/2. Use constraint f(z)=z and functional minus ∫ ψ_t(z)dμ(z), where ψ_t(z)=(1+clip(z/t,−1,1))/2=P(z+U_t≥0) is continuous and bounded. Since d≥2, s=1/d≤1/2. A Dirac at z≥0 gives ≥1/2>τ_d. All other extremizers have mean zero and density on [−a,b] given by a positive affine function raised to power d−1 (the s-affine density exponent is (1−s)/s), nondegenerate a,b>0. Hence monotone or constant density. It suffices to prove strict inequality for every such density: existence of a minimizing extreme point on the fixed compact interval implies strict bound for original law, no uniform limiting gap needed. This use of localization is a classical tool, not new.

For mean-zero continuous law Z with such density f, put H(x)=P(Z≥x)+P(Z≥−x), x≥0. Then
 E Z=∫_0^∞(H(x)−1)dx=0,
 P(Z+U_t≥0)=(2t)^−1 ∫_0^t H(x)dx.
A constant density is symmetric by zero mean. For strictly decreasing density, median support midpoint lies above mean: direct pairing −a+b endpoints at equal offsets gives E Z≤(b−a)/2, strict unless density constant. Thus a≤b. On [0,a], H′(x)=f(−x)−f(x)>0 in the interior, and for x≥a we have P(Z≥−x)=1, so H(x)≥1. By classical Grünbaum inequality P(Z≥0)≥τ_d: the power-affine law is exactly the axial marginal of a d-dimensional convex body with sections (d−1)-balls of radius proportional to the affine function, whose centroid is zero by symmetry and mean condition. Therefore H(0)≥2τ_d and H(x)>2τ_d on a neighborhood immediately to the right of zero, with H≥2τ_d everywhere. The average is strictly >τ_d. For strictly increasing density, a≥b by the reversed midpoint comparison. On [0,b], H is decreasing; after b, H=P(Z≥−x)≤1 and increases to 1. Thus H−1 has at most one sign change of positive to negative (and by the zero total integral begins nonnegative). Every prefix integral ∫_0^t(H−1)≥0: before crossing nonnegative, after crossing equals minus a nonpositive tail. Hence the smoothed probability is ≥1/2>τ_d. This proves the claimed strict smoothed inequality.

For X uniform on A, Y uniform B independent, any nonzero u gives Z=u·X a 1/d-concave probability by Brunn–Minkowski: pushforward of 1/d-concave uniform volume under linear map retains this concavity, mean zero. v·Y for v≠0 has an even nonincreasing density on positive halfline, by symmetry and Brunn's section concavity. In k=1 it is uniform, and in k≥2 the section density's positive power is concave, ensuring symmetric monotone. By elementary layer cake it is a mixture of U_t, t>0: represent density as integral of indicators of intervals [−t,t], multiply indicator weight by 2t to normalize to a probability mixture, endpoints irrelevant, zero-radius levels have zero weight. Thus P(Z+v·Y≥0)>τ_d by conditional strictness for each positive t. If u=0, symmetric nondegenerate v·Y has half probability, still strict. If v=0, classical Grünbaum bound gives ≥τ_d; applying both signs yields each halfspace bound.

For d-simplex A, equality in classical Grünbaum iff cone with base in a hyperplane orthogonal to u and apex on positive side. Since a simplex has just d+1 facets, exactly d+1 such oriented directions, and no antipodal repeats when d≥2 since τ_d<1/2. Each hyperplane through centroid parallel to facet cuts off the homothetic apex simplex with linear scale d/(d+1), mass τ_d. All oblique directions involving B are strictly above τ_d. Thus at (0,0) depth exactly τ_d and exactly d+1 realizing hyperplanes. At any p=(x,y) with x≠0, choose one of the apex-oriented minimizing normals u_i with u_i·x>0; the positive hull of these outward-to-apex directions is all R^d (they are negatives of outward facet normals up to sign chosen toward apex; positive weights sum zero). Translation of the halfspace to p strictly reduces its mass below τ_d, provided p interior. If p=(0,y), y≠0, tilt one such cut to (u_i,ε v) with v·y>0. Its mass is E[P(Z≥−ε v·(Y−y)|Y)], derivative at ε=0 equal f_Z(0) E[v·(Y−y)]=−f_Z(0)v·y<0 (bounded Y and density continuous positive at zero). So depth strictly smaller. Boundary points have depth0 using supporting plane hence no ambiguity. Unique deepest point established.

## Theorem B: complete triangular-bipyramid classification

Let T be any triangle in R² centered at 0, with vertices v1,v2,v3 satisfying v1+v2+v3=0, and let g_T be its Minkowski gauge. Let K={ (x,z): g_T(x)+|z|≤1 }, the bipyramid over T with two opposite apices on its vertical axis (any common height is removed by linear scaling). Centroid 0. Exactly four hyperplanes through 0 are barycentric: horizontal z=0 and the three vertical planes containing lines through 0 parallel to a side of T. These three vertical planes realize depth 4/9, and the horizontal plane bisects volume. For regular T this is exactly PTW §5. In fact arbitrary centered triangle affine extension is immediate.

1. For a vertical plane over line Rw, let ℓ_+, ℓ_- be positive and negative radial lengths of T. In (s,z) coordinates its section has |z|≤1−s/ℓ_+ for 0≤s≤ℓ_+, and 1+s/ℓ_- for −ℓ_-≤s≤0. z-moment zero by reflection, s-moment proportional to ℓ_+²−ℓ_-², hence centroid0 iff equal lengths. Write affine barycentric coordinates of tw as 1/3+t b_i with Σb_i=0. Then ℓ_+=1/(−3 min b_i) and ℓ_-=1/(3 max b_i), assuming w unit. Equal iff min+max=0, equivalently one b_i=0. Exactly 3 (unoriented) lines parallel to sides. Each vertical halfspace for apex-oriented normal selects equal fraction of every homothetic layer (1−|z|)T; that fraction 4/9 by planar simplex centroid cut parallel to side. The complementary direction is 5/9. Horizontal plane itself centroid0 and caps 1/2 each.

2. Any nonvertical plane through 0 is z=a·x, a∈R². Under linear parameter x the section bounds D={x:g_T(x)+|a·x|≤1}; planar centroid condition equivalent to D centroid0 since Jacobian √(1+|a|²) is constant. If a≠0, after reversing sign of a (doesn't change D) and permuting vertices, write a·v1=p≥0, a·v2=q≥p, a·v3=−r, r=p+q>0. Partition D into three cones generated by consecutive pairs of T's vertices. On a cone x=s v_i+t v_j with s,t≥0, gauge is s+t. Since v1+v2+v3=0, all absolute determinants |det(v_i,v_j)| equal Δ>0, so common first-moment multiplier is Δ/6. Compare coefficients of v_i in vector ∫_D x dx/(Δ/6) as follows.

Same-sign cone pair (p,q): triangular domain (1+p)s+(1+q)t≤1. Its coefficient for v_i is 1/((1+p)^2(1+q)), and reverse for v_j.

Opposite-sign pair (p,−r): the cone domain is union of triangles with vertices 0, (1+p)^−1 v_i, m=(r v_i+p v_j)/(p+r), and 0,m,(1+r)^−1 v_j. This also covers p=0 by degenerate first triangle. A triangle first moment equals area times sum of vertices divided by 3. Thus coefficient of positive vertex is
 F(p,r)=p/((p+r)(1+p)^2)+pr/((p+r)^2(1+p))+r²/((p+r)^2(1+r)),
 and of negative vertex F(r,p). Hence
 C_p=1/((1+p)^2(1+q))+F(p,r),
 C_q=1/((1+q)^2(1+p))+F(q,r),
 C_r=F(r,p)+F(r,q).
As the only linear dependence of vertices is v1+v2+v3=0, centroid0 iff C_p=C_q=C_r.

3. Exact algebra excludes all a≠0. If q=p+h>p≥0, let
 A=1+p, B=1+q, R=1+r, S=p+r, U=q+r,
 N(p,r)=p(1+r)(p+r)+pr(1+p)(1+r)+r²(1+p)^2.
Then F(p,r)=N(p,r)/((p+r)^2(1+p)^2(1+r)).
Multiply C_p−C_q by positive A²B²R S²U². Numerator equals
 h R S²U²+N(p,r) B² U²−N(q,r) A²S².
Substitute q=p+h, r=2p+h, and expand. It equals h times the following polynomial in h with all nonnegative coefficients:
 h^0 : 147 p^4+396p^5+216p^6+48p^7
 h^1 : 294p^3+990p^4+648p^5+168p^6
 h^2 : 207p²+936p^3+750p^4+228p^5
 h^3 : 60p+414p²+420p^3+150p^4
 h^4 : 6+84p+114p²+48p^3
 h^5 : 6+12p+6p².
This exact 23-term expansion, verified by integer polynomial convolution, is strictly positive even p=0 because h>0. Thus unequal p,q impossible. If p=q>0, r=2p and direct substitution gives
 C_p−C_r=p(5+8p)/(3(1+p)^3(1+2p)^2)>0.
Case p=q=0 forces r=0 and a=0, the horizontal plane. This completes exact four-plane classification.

4. To identify actual depth minima, use source Proposition 11 (Dupin criticality): every minimizing halfspace through interior point gives a barycentric section. With only four possible planes, minimum 4/9 realized exactly by the three vertical planes as above (horizontal gives 1/2). At 0, three apex-oriented normals sum zero up to positive weights (in regular case exactly sum zero). For any p, one u_i·p≥0 so cap mass ≤4/9, establishing maximal depth at zero. If horizontal projection of p nonzero, one u_i·p>0 gives strict. For p=(0,y) with nonzero y, a small tilt of one minimizing vertical cut in direction of sign y shifts its breakpoint through p and reduces mass to first order: the cap through zero is differentiable in direction by PTW Proposition 11 and derivative zero (barycentric), whereas fixed-direction cap's derivative in offset is minus positive section area. Thus strict. Alternatively use known uniqueness of deepest point for convex uniform laws (source p2). No nonvertical min beyond classification.


For the exact historical scope, prior work and AI review see the article. The general earlier Grünbaum question and the known three-cut existence result are not included.
