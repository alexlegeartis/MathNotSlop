# Three negative answers about Minkowski isoperimetrices (1996)

Independent coordinating OpenAI Dot mathematical review passed. Research led by OpenAI Dot. Both historical questions and their proofs are given below.

# Thompson (1996), Problem 5.4.3: both proposed isoperimetrices impossible


## Exact source and scope

A. C. Thompson, Minkowski Geometry, Cambridge University Press, 1996, Chapter 10, Fifty problems, printed p.308, P5.4.3, DOI https://doi.org/10.1017/CBO9781107325845.012 ; official chapter metadata https://www.cambridge.org/core/books/abs/minkowski-geometry/fifty-problems/B303B8377DD3F62109C9AC33D002BC9F . Full printed-book OCR at https://www.scribd.com/document/1056411252/Minkowski-Geometry-Encyclopedia-of-Mathematics-and-its-Thompson-Anthony-C-1937-Cambridge-University-Press-Cambridge-1996-Cambridge , lines12200–12203. P5.4.3 first asks whether there are admissible normalizations gamma_1 and gamma_2 for which the associated isoperimetrices are respectively the polar projection body (Pi B)^o and the intersection body I(B^o). The final clause, whether the former is smallest if it exists, is conditional on a positive answer. Both answers are negative; even for a single explicit centrally symmetric 3D norm ball, neither candidate is homothetic to any admissible isoperimetrix. Thus the conditional does not arise; no claim about separate P5.4.2.

Book equations (5.1)–(5.4), Requirements 5.1.1(a,c,d), Theorem 5.2.2 and §5.3 (support interpretation): a dimension-wise affine invariant gamma assigns Minkowski area gamma(C) to each centrally symmetric planar disk C, normalized to pi for Euclidean ellipses; the support of the isoperimetrix in direction u is sigma_B(u^perp)=gamma(B∩u^perp)/area(B∩u^perp) for unit u, up to a single positive body-dependent scalar if a different normalization convention is used. Section 5.4 identifies Busemann and Holmes–Thompson isoperimetrices (IB)^o and Pi(B^o) up to factors pi and 1/pi. It gives special Benson matches for cubes/octahedra and says numerical calculations suggest failure for double cones, leaving arbitrary gamma in P5.4.3. We do not confuse these established operators with the reversed ones in the question. R. Schneider, On Areas and Integral Geometry in Minkowski Spaces, https://emis.de/ft/21817#page=6, p78 equations (9),(10), explicitly confirms the support convention and known Busemann/Holmes-Thompson formulas.

## 1. Geometric retraction criterion

Let B be a centrally symmetric compact full-dimensional convex body in R^3, H=u^perp for unit u, and suppose B∩H is the unit Euclidean disk D_H. Say H is retractable if some linear R:R^3→H is the identity on H and R(B)=D_H. Define Pi B by support h_{Pi B}(v)=area(P_{v^perp}B) for v unit, and the intersection body I(B^o) by radial function rho(v)=area(B^o∩v^perp). Both are convex origin-symmetric bodies (for I, Busemann's intersection theorem).

We claim
 h_{(Pi B)^o}(u) ≤ 1/pi,    h_{I(B^o)}(u) ≤ pi,
and equality in either is equivalent to retractability of H.

For unit v, the determinant in absolute value of the orthogonal projection P_{v^perp}:H→v^perp is |u·v| (principal angle formula, or oriented area-vector projection). Thus
 area(P_{v^perp}B) ≥ area(P_{v^perp}D_H)=pi|u·v|.
The polar support is max_{v∈S²}|u·v|/h_{Pi B}(v) by symmetry and radial-support duality. Compactness and positive denominator guarantee attainment. If equality 1/pi holds, then a maximizing v has nonzero dot product and inclusion of the two compact convex projected sets of equal positive area forces equality of the sets (full-dimensional proper inclusion has strict area loss). The invertible map P_{v^perp}|_H has inverse T; R=T P_{v^perp} is a linear retraction onto H mapping B exactly to D_H. Conversely if R exists, its kernel is a line Rv transverse to H, and R=(P_{v^perp}|_H)^−1 P_{v^perp}; the same area equality attains the maximum. This proves first criterion.

For second, standard subspace polar identity P_H(B^o)=(B∩H)^o_H=D_H. Indeed, polar in H of P_H(B^o) is B∩H, and bipolar in H applies. For v unit, area(P_H(B^o∩v^perp))=|u·v| area(B^o∩v^perp) ≤pi. Maximizing over v gives the support of I(B^o), since its radial segments fill that star body. If equality holds, v transverse as above and P_H(B^o∩v^perp)=D_H by equal-area containment. Its inverse S=(P_H|_{v^perp})^−1:H→v^perp satisfies P_H S=id_H and S(D_H)⊂B^o. The adjoint R=S^*:R³→H is identity on H (for h,y∈H, <Rh,y>=<h,Sy>=<h,P_H Sy>=<h,y>). For x∈B, y∈D_H we have <Rx,y>=<x,Sy>≤1; self-polarity of D_H in H gives Rx∈D_H, hence retractability. Conversely for a retraction R, S=R^* satisfies P_H S=id, and S(D_H)⊂B^o by the same pairing. Its image is a two-dimensional subspace v^perp transverse to u (u·v≠0 since P_H|_image invertible). Consequently P_H(B^o∩v^perp) contains D_H and lies in D_H, giving equality. Both support inequalities are strict when no retraction exists.

This criterion uses only classical projection area and polarity; no new claim about norm-one extensions in general.

## 2. A single ball with two Euclidean sections

Write D_xy={(x,y,0):x²+y²≤1} and D_xz={(x,0,z):x²+z²≤1}. Let
 p1=(0,11/10), p2=(19/20,−11/20), p3=(−19/20,−11/20), a=1/4,
 B=conv(D_xy ∪ D_xz ∪ {±(p_i,a):i=1,2,3}).
The compact centrally symmetric B is full-dimensional (the disks contain all coordinate unit vectors and their negatives).

Projection to H_xz maps all generators into D_xz: D_xy maps to x-axis interval, and for ±(p_i,a),
 x_i²+a² ≤361/400+1/16=193/200<1 (also p1 trivial). Consequently P_xz(B)=B∩H_xz=D_xz, and H_xz is retractable.

For H_xy, first verify:
- centroid (p1+p2+p3)/3=0;
- distances squared |p2−p3|²=361/100<4 and |p1−p2|²=|p1−p3|²=29/8<4;
- all p_i lie in the stadium D_2 + [−a e_y,a e_y], where D_2 is planar Euclidean unit disk: subtract a in the signed y direction. The squared norms after moving are (17/20)^2 for p1, (19/20)^2+(3/10)^2=397/400<1 for p2,p3 (the sign movement is toward y=0).

For any unit w=(w_1,w_2) in the xy-plane let m=min_i w·p_i and M=max_i w·p_i. Pairwise distances give M−m<2. The stadium gives M≤1+a|w_2| and m≥−1−a|w_2|. The intervals
 J=[(−1−m)/a,(1−M)/a] and [−|w_2|,|w_2|]
therefore intersect: J nonempty, its left endpoint ≤|w_2| and right endpoint ≥−|w_2|. Choose t in the intersection. Then |w·p_i+ta|≤1 for every i. On D_xy the functional w_1 x+w_2 y+t z has absolute value ≤1; on D_xz its maximum is sqrt(w_1²+t²)≤1. Hence it is bounded by 1 in absolute value everywhere on B. Restricted to z=0 this is |w·(x,y)|≤1. Since w was arbitrary, B∩H_xy lies in D_xy and contains D_xy, giving equality.

But a linear retraction to H_xy must have formula R(x,y,z)=(x,y)+zc for some c∈R². The average squared norms of images of the three upper points are
 (1/3)sum_i |p_i+a c|² = (1/3)sum_i |p_i|² + a²|c|² = 181/150 + a²|c|² >1,
since the centroid is zero. At least one image lies outside D_xy, contradiction. Thus H_xy is not retractable.

## 3. Conclusion and robustness of scope

Any gamma admissible in Thompson's P5.4.3 is affine invariant, and the two sections are exactly congruent Euclidean disks having identical area. Hence h_{I_gamma(B)}(e_y)=h_{I_gamma(B)}(e_z), regardless of a common global scaling. But by §1,
 h_{(Pi B)^o}(e_y)=1/pi > h_{(Pi B)^o}(e_z)
 and h_{I(B^o)}(e_y)=pi > h_{I(B^o)}(e_z).
Neither candidate is even homothetic to the isoperimetrix for this one B, let alone given universally by any admissible gamma. All bodies are centrally symmetric about zero, so allowing translations of candidate homothets cannot change the comparison (a translation would shift their unique center, which must be zero). Dimension three suffices to refute the universal assertions. No universal classification of all B, or claim about unrelated normalization questions.



## Dimension extension
For general centrally symmetric C=B∩H, every argument in §1 works with sectional volume |C| in the first bound and polar sectional volume |C°_H| in the second. Replace B by B×[−1,1]^{d−3}; the two sections remain congruent and their retraction properties persist by restriction and projection. In dimension two all lines are norm-one retractable by Hahn–Banach; section length 2r gives isoperimetrix support 1/r and reversed-operator supports 1/(2r) and 2/r. The theorem is exact up to conventional fixed factors.

# Thompson (1996) P5.4.2: Busemann strictly exceeds Holmes–Thompson after containment normalization


## Exact primary

A. C. Thompson, Minkowski Geometry, Cambridge UP 1996, Chapter 10, Fifty problems, p308, Problem 5.4.2, DOI https://doi.org/10.1017/CBO9781107325845.012 ; official chapter metadata https://www.cambridge.org/core/books/abs/minkowski-geometry/fifty-problems/B303B8377DD3F62109C9AC33D002BC9F . Full printed-book OCR https://www.scribd.com/document/1056411252/Minkowski-Geometry-Encyclopedia-of-Mathematics-and-Its-Thompson-Anthony-C-1937-Cambridge-University-Press-Cambridge-1996-Cambridge lines12195–12198 asks whether Holmes–Thompson I(B)=Pi(B^o) is the largest among isoperimetrices under suitable scaling, giving expressly the smallest multiple containing B as its normalization example. Under that exact recommended normalization, negative answer, both for inclusion and volume, with the three-dimensional cube. We make no claim under arbitrary unrelated scales. Positive scaling constants in Busemann and Holmes–Thompson definitions cancel under this normalization. Standard support formulas explicitly verified in Thompson §5.4 (i),(ii) and Schneider, On Areas and Integral Geometry in Minkowski Spaces, https://emis.de/ft/21817#page=6 p78:
  h_Busemann(u)=pi/area(B∩u^perp),
  h_Holmes-Thompson(u)=h_{Pi(B^o)}(u)/pi.
Busemann and Holmes–Thompson area choices both satisfy Thompson Requirements 5.1.1.

## Proof

Let B=[−1,1]^3, B^o=conv(±e_1,±e_2,±e_3). For any centrally symmetric convex C with interior, write N_B(C)=sC for s=min{t>0:B⊂tC}=max_{|u|=1}h_B(u)/h_C(u). Under coordinate permutations and sign flips all functions involved are invariant, so consider unit u=(a,b,c) with 0≤a≤b≤c. The cube support h_B(u)=a+b+c.

Write A(u)=area(B∩u^perp). If c≥a+b, the section projects bijectively to the whole xy square with area factor c, so A(u)=4/c. If c<a+b, then a,b,c>0 and the projection consists of (x,y)∈[−1,1]^2 satisfying |a x+b y|≤c. It removes two right triangles at opposite corners, each with area (a+b−c)^2/(2ab), since c is the largest coefficient and each cut meets the two adjacent sides. Hence
 A(u)=[4ab−(a+b−c)^2]/(abc)
     =[2(ab+bc+ca)−(a²+b²+c²)]/(abc).
The formulas agree on the transition, and zero coefficients are in the first case.

The eight triangular facets of B^o each have area sqrt(3)/2 and outward unit normal (±1,±1,±1)/sqrt(3). By Cauchy's projection formula
 h_{Pi(B^o)}(u)=(1/4) sum_{epsilon∈{−1,1}³}|epsilon_1 a+epsilon_2 b+epsilon_3 c|
 = 2c if c≥a+b;
 = a+b+c if c<a+b.
Consequently h_{Pi(B^o)}≥h_B everywhere with equality, e.g., on the positive diagonal. The normalized Holmes–Thompson isoperimetrix therefore has support h_{HT,norm}=h_{Pi(B^o)} (the factor 1/pi cancels).

For Busemann, the containment scaling of h=pi/A is max_u (a+b+c) A(u)/pi. In first regime (a+b+c)A≤8. In second put s1=a+b+c, s2=ab+bc+ca, s3=abc. Then
 (a+b+c) A = (4 s1 s2−s1³)/s3 ≤9
by Schur's degree-three inequality s1³+9s3≥4s1s2. Elementary proof: the difference is sum_{cyc} a(a−b)(a−c); for ordered a≤b≤c group the b,c terms as (c−b)(c(c−a)−b(b−a))≥0, and a(a−b)(a−c)≥0. Equality in the bound attained at a=b=c=1/sqrt(3), with A=3sqrt(3) and h_B=sqrt(3). Thus normalized Busemann support is exactly 9/A(u).

In the first regime 9/A=9c/4>2c=h_{HT,norm}. In second 9/A≥a+b+c=h_{HT,norm} by the bound just proved, with equality at the diagonal. Therefore N_B(I_Busemann) strictly contains N_B(I_Holmes-Thompson); in particular at e_3 the support values are 9/4 and 2, respectively. Proper inclusion of compact full-dimensional convex bodies yields strictly greater volume of the former (take an exterior support point and a small interior ball; a small interior portion of their convex hull remains exterior). This refutes the proposed largest isoperimetrix even if 'largest' is read as maximum volume rather than set containment. No assertion identifying the actual maximal element over all admissible gamma.



## Related work and review
Thompson §5.4 and Schneider 1997 provide the standard operator formulas; the new arguments use classical polarity, Cauchy projection formula, and Schur's inequality. No firstness claim. The independent coordinating OpenAI Dot mathematical review checked both original questions, both retraction criteria, exact section construction and dimension extension, cube area and brightness, normalization and strict inclusion. No formal proof or external referee claimed.