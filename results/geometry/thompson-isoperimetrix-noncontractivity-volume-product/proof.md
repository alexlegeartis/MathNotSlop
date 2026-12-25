# Thompson 1996, Problems 6.2.1 and 6.2.2: neither Holmes–Thompson isoperimetrix map nor its square is nonexpansive

Exact original: Anthony C. Thompson, *Minkowski Geometry*, Encyclopedia of Mathematics and its Applications 63, Cambridge University Press (1996), Fifty problems, p.309, P6.2.1 and P6.2.2. Official chapter DOI https://doi.org/10.1017/CBO9781107325845.012 ; readable page text https://www.scribd.com/document/1056411252/Minkowski-Geometry-Encyclopedia-of-Mathematics-and-its-Thompson-Anthony-C-1937-Cambridge-University-Press-Cambridge-1996-Cambridge lines12234–12236. P6.2.1 asks whether either I or I² is contractive for Banach–Mazur distance Δ; P6.2.2 asks whether I² is contractive for Δ₁. Here I(B)=Π(B°) up to scalar, with usual Euclidean identification of dual spaces, from §6.2 p195. Theorem6.2.1 and following Remark(iv) p196 credit Clack [112], PhD thesis *Some Minkowski Geometry and the Isoperimetric Problem*, Dalhousie (1989), for noncontractivity of I in Δ₁, but expressly leave I² in Δ₁ and both I/I² in Banach–Mazur unresolved. Δ₁ is the homothety distortion log(max h_K/h_L · max h_L/h_K), §2.4 p62–63; Δ is its infimum under nonsingular linear alignment, p63. Thus normalized or unnormalized I makes no difference.

Theorem. For every d≥3 the map I is not 1-Lipschitz for Δ. For every d≥4 the map I² is not 1-Lipschitz for Δ, and hence not for Δ₁ (we will explicitly upper-bound initial Δ₁). In d=2 both maps are isometries, as source already notes. The universal original questions are therefore BOTH NEGATIVE, with no assertion that I² fails in d=3. A particularly simple exact shear counterexample to P6.2.2 in each d≥4 is also given below.

**One family suffices.** Write C=[−1,1]^d and D=C°={x:Σ|x_i|≤1}. Let Bε=(C+εD)°, B₀=D, ε>0 small. Polar involution preserves Δ₁, and h_{C+εD}/h_C=1+ε max|u_i|/Σ|u_i| has extrema 1+ε and 1+ε/d. Therefore
  Δ(Bε,D) ≤ Δ₁(Bε,D)=log((1+ε)/(1+ε/d))=(1−1/d) ε+O(ε²).

**First projection.** Uniformly on the unit sphere,
  2^{1−d} h_{Π(C+εD)}(u) = Σ_i |u_i| + ε Σ_{i<j} max(|u_i|,|u_j|) + O(ε²).    (1)
To check (1), let p_i=P_{u⊥}e_i. The projection of C is the zonotope sum of segments [−p_i,p_i]. Its volume is 2^{d−1} Σ_i |u_i|, since the Gram determinant of d−1 projected coordinate axes deleting index i is u_i². For the linear coefficient in ε, expand volume of ε P_{u⊥}D plus these segments by repeated extrusion. A subset of d−2 segments with index set leaving out i,j contributes 2^{d−2} times the (d−2)-parallelotope volume times the width of P_{u⊥}D orthogonal to their span (in u⊥). Its Gram determinant is u_i²+u_j², and the unit complementary direction is (u_j e_i−u_i e_j)/sqrt(u_i²+u_j²). Since h_D=max |coordinates|, that product including width equals 2^{d−1} max(|u_i|,|u_j|). In rank-deficient cases the term is zero and extends continuously. This extrusion expansion follows by V_m(A+[−p,p])=V_m(A)+2||p||V_{m−1}(proj A), including lower-dimensional compact convex A by limiting, and projection commutes with adding other segments. Coefficients of order ε² and higher are uniformly bounded by replacing each projected body and segment in any coefficient by the corresponding radius-√d ball, or by the same finite extrusion expansion and the bound ||p_i||≤1. The sum is finite; this proves uniform remainder.

For Qε=2^{1−d}Π(C+εD), P=Q₀=C. At axis u=e_i, the relative support expansion is 1+(d−1)ε+O(ε²); at u=(1,…,1), it is 1+((d−1)/2)ε+O(ε²). Consequently Δ(Qε,P)≥((d−1)/2) ε+o(ε) by the alignment lemma below (low test diagonal has unique supporting vertex, high test axis has stabilizer-average supporting point on its line). Since (d−1)/2 >1−1/d for d>2, this disproves nonexpansivity of I.

**Second projection.** Define Hε by
   Σ|x_i| + ε Σ_{i<j} max(|x_i|,|x_j|) ≤ 1.
Equation (1), homogeneity and the positive lower bound for the gauge on S^{d−1} show (1−O(ε²))Hε ⊂ Qε° ⊂ (1+O(ε²))Hε, with constants independent of directions. Projected (d−1)-volumes differ by O(ε²), uniformly, by monotonicity and boundedness. Hence it suffices to calculate relative derivatives of projections of Hε. At ε=0 it equals D, and the new baseline P=ΠD is a full-dimensional polytope.

For a coordinate axis e1, projection is exactly its central section, because gauge is even in each coordinate and nondecreasing in absolute values. On the positive orthant of d−1 coordinates x_j≥0, write m=d−1, t=Σ_j x_j and X_j=x_j/t. The X live on the standard (m−1)-simplex. Gauge is
 t[1+ε A(X)], A(X)=1+Σ_{i<j among m}max(X_i,X_j).
By the standard radial-simplex change of variables, volume ratio to ε=0 is E[(1+ε A(X))^{-m}], where X is uniform on this simplex (density from coordinate Jacobian t^{m−1}, integrate t from 0 to 1/(1+ε A)). Thus derivative is −m E A. E max(X_i,X_j)=3/(2m): for m≥2, pair sum has expectation 2/m and conditional split R=X_i/(X_i+X_j) is uniform on [0,1], with E max(R,1−R)=3/4. Hence relative axis expansion
  1−m(1+3(m−1)/4) ε+O(ε²).     (2)

For direction u=(e1+e2)/√2, introduce orthonormal projection coordinate v=(e1−e2)/√2 and remaining coordinates. For any fixed projection, averaging the two points related by (x1,x2)↦(−x2,−x1) preserves projection and decreases the convex gauge, so membership is equivalent to the representative x1=−x2. In a positive orthant of projection coordinates write a=|x1|=|x2|=|v-coordinate|/√2 and b_j=|x_j|, j≥3, and set t=2a. Then gauge is t+Σ b_j + ε A_raw with
  A_raw = t/2 + Σ_{j=3}^d max(t,2b_j) + Σ_{3≤j<k≤d} max(b_j,b_k).
Constant Jacobian from v-coordinate to t cancels in normalized volume, and the same m-simplex integration applies. E t=1/m; E max(t,2b)=7/(3m), since conditional uniform split integrates max(R,2(1−R)) to 7/6, times E sum 2/m. Therefore relative expansion of projection volume is
  1−[1/2 + 7(m−1)/3 + 3(m−1)(m−2)/4] ε+O(ε²).     (3)
Both expansions hold rigorously for Π(Qε°), from the O(ε²) sandwich. Axis derivative is smaller than pair derivative by
  m(1+3(m−1)/4)−[1/2+7(m−1)/3+3(m−1)(m−2)/4]=(d+1)/6.
The baseline h_P(u) is a constant multiple of E|Σ_i s_i u_i| for independent fair signs s_i: facets of D normal to all sign vectors, with equal areas, by the Cauchy projection formula. At each axis the support point is unique (no sign dot product is zero). At pair direction the stabilizer average of an exposed point lies on its own line. The alignment lemma yields
 Δ(Π(Qε°),ΠD) ≥ ((d+1)/6) ε + o(ε).
The difference between this coefficient and the input upper coefficient 1−1/d is (d−2)(d−3)/(6d)>0 for d≥4. As I²(Bε) is homothetic to Π(Qε°), this proves both its BM and Δ₁ noncontractivity from the same family. In particular in d4 the initial coefficient is at most 3/4 while output coefficients are at least 3/2 for I and 5/6 for I².

**Alignment lemma (no implicit restriction to the identity).** Let P be a full-dimensional origin-symmetric polytope invariant under signed coordinate permutations, Qε corresponding invariant convex bodies with d_H(Qε,P)=O(ε). Suppose for fixed nonzero directions u (low) and v (high) the relative support values are h_{Qε}(u)/h_P(u)=1+aε+O(ε²) and h_{Qε}(v)/h_P(v)=1+bε+O(ε²), with a<b. Assume h_P is differentiable at u with gradient parallel to u; assume the stabilizer of v in signed permutations has fixed space span(v). Then
  liminf_{ε→0+} Δ(P,Qε)/ε ≥ b−a.
Proof: choose near-optimal nonsingular linear maps Tε and scalar normalization with P⊂TεQε⊂ (1+δ_ε)P, where log(1+δ_ε)=Δ(P,Qε)+o(ε), hence δ_ε=O(ε) by the identity comparison. They and their inverses are uniformly bounded. On a subsequence realizing the liminf, Tε→T₀ with T₀P=P. Left-compose by T₀^{-1}; inclusions are preserved, Tε→Id. Then h_{TεP}(w)−h_P(w)=O(ε)||w|| uniformly. To see Tε−Id=O(ε), for each vertex z of P choose d independent normal directions w_j in its full-dimensional open normal cone. Eventually Tε^T w_j stays in that cone. The support differences are w_j·(Tε−Id)z=O(ε), hence (Tε−Id)z=O(ε). Vertices span the space; done. Write Tε=Id+ε Mε with Mε bounded, pass to a convergent subsequence Mε→M.

For every direction in the signed-permutation orbit of u, the supporting point of P is unique and equals h_P(u)u/||u||² after the same rotation. Since Qε→P and Tε^T u→u, all supporting points for Qε in directions u and Tε^T u tend to this unique point (compactness and uniform support convergence). Bounding support difference above and below using those points gives
  h_{TεQε}(u)/h_P(u)=1+ε[a+uᵀMu/||u||²]+o(ε),
and likewise at each orbit member. The lower sandwich implies all these coefficients ≥0. Arithmetic average over the finite orbit is a+tr M/d because signed permutations kill off-diagonal terms and equalize diagonal terms. Thus tr M/d≥−a.

For each direction in the orbit of v, choose a supporting point of Qε and average its stabilizer. By convexity it is still supporting, and by the fixed-space premise it equals h_{Qε}(v)v/||v||². Testing this point yields
  h_{TεQε}(v)/h_P(v)≥1+ε[b+vᵀMv/||v||²]+o(ε).
The upper sandwich and averaging yield liminf δ_ε/ε ≥ b+tr M/d≥b−a. The finite orbit argument applies at axis, pair, and full diagonal directions as used above: unused coordinate signs and permutations of used coordinates leave only the direction line. For I, unique support at full diagonal of cube; for I², unique support at axis of ΠD and sign symmetry. This proves the lemma and both main assertions.

**Simpler exact P6.2.2 alone.** Let B=D=ℓ1 unit ball, S=Id+ε e1(e2+…+ed)^T, 0<ε<2/(d−1). Input Δ₁(D,SD)=2log(1+ε), because induced ℓ1 norms of S and S^{-1} both equal 1+ε. GL covariance Π(TK)=|det T| T^{-T}ΠK implies I(TB) is homothetic to T I(B) and likewise I². Since I(D) is cube and I²(D) is homothetic to Z=ΠD, whose support is normalized to h_Z(u)=E|Σ s_i u_i|, take u=e1+e2. Then h_Z(u)=1 and
 h_Z(S^T u)=E|s1+s2+ε(s2+…+sd)|=1+ε(1+E|s2+…+sd|)/2.
Conditional on s1=s2, main sign unchanged because ε(d−1)<2 and the expectation contribution is 1+ε/2; on the opposite-sign event it is ε E|s2+…+sd|/2. For d≥4, E|sum of d−1 signs|≥E|sum of 3 signs|=3/2, by conditional Jensen for each added independent sign. Thus ratio≥1+5ε/4. Reflection R in coordinate1 preserves Z and conjugates S to S^{-1}; hence both containment factors entering Δ₁(Z,SZ) equal and each ≥1+5ε/4. This gives strict explicit violation. This last example is not a BM counterexample (the inputs are linearly equivalent); use the family above for P6.2.1.

## Priority and scope
The source explicitly acknowledges Clack (1989) for single I failure in Δ₁, so this well-understood older clause is not counted. The exact two numbered questions here are 6.2.1 (both maps under BM) and 6.2.2 (squared map under Δ₁); the latter also follows from the same main proof. No claims about Busemann intersection-based P7.2.1/2 or strict contraction in every dimension. Targeted modern exact author/number/contractive/isoperimetrix/Banach–Mazur searches including AIRR did not locate this exact result; full Clack thesis not inspected (author's source itself distinguishes). Full live official LTS 86454 rows (SHA256 6916b7b41abe9dece37bf5318d0773f6670aa99cb8f3900c21df48dc6a07fb5f), exact aliases no hit. Current public main README 667336 bytes SHA256 f842854dc4b914cb60f7d7464c9348e69c0abe0c55b044e512415a67bb762daf; only Thompson P50 and P5.1.3 found by author/source DOI, distinct. No absolute priority claim. Freeze 2026-12-25, independent mathematical and primary-source review completed.


# Thompson 1996 Problem 6.5.5: the volume product can decrease under the Holmes–Thompson isoperimetrix map

Exact primary: Anthony C. Thompson, *Minkowski Geometry*, Cambridge University Press, 1996, Fifty problems p310, Problem 6.5.5, DOI https://doi.org/10.1017/CBO9781107325845.012. Readable book page https://www.scribd.com/document/1056411252/Minkowski-Geometry-Encyclopedia-of-Mathematics-and-its-Thompson-Anthony-C-1937-Cambridge-University-Press-Cambridge-1996-Cambridge lines12261–12262, supplemented by §6 p217 lines8394–8396, which explicitly interprets the proposed inequality as nondecrease of volume product under I(B)=Π(B°) up to scalar. Thus OCR loss of an equality bar does not change the intended question. Write M(K)=|K||K°|. We show strictly M(I(B))<M(B), even for rational centrally symmetric polytopes in d=3, and for all dimensions d≥3. Normalization of I is immaterial since M is dilation-invariant.

## An elementary explicit 3D counterexample
Let C=[−1,1]^3, 0<t<1, Y_t=C∩{Σ_i|x_i|≤3−t}, and B_t=Y_t°. The support function of Y_t is h_Y(u)=Σ_i |u_i|−t min_i|u_i|: in the positive orthant maximize by keeping the two largest-demand coordinates at 1 and the remaining one at 1−t. Hence the polar is {Σ_i|x_i|−t min_i|x_i|≤1}. The cube has eight corners cut off by tetrahedra of edge-leg t. Their interiors are disjoint for t<1. Thus |Y_t|=8−8t³/6=8−4t³/3.
In the positive orthant of the polar, partition by which coordinate is minimum, say x1=r, x2=r+a, x3=r+b. The linear change has absolute determinant one and the polar condition is (3−t)r+a+b≤1, with r,a,b≥0. Each of three regions has volume 1/[6(3−t)] and the eight orthants are congruent, so |B_t|=4/(3−t). In particular
  M(B_t)/M(C) = (3/(3−t))(1−t³/6).
For t=1/10 this is 5999/5800.

Now Y_t has six axial facets, each square with four corner triangles of legs t removed, area4−2t². The eight further facets have outer normals s/√3, where s∈{−1,1}³, and are equilateral triangles of side sqrt2 t, area √3 t²/2. Cauchy projection formula yields
 h_{ΠY_t}(u)=(4−2t²) Σ |u_i| + (t²/4) Σ_{s∈{−1,1}³}|s·u|.
Since each |s·u|≤Σ_i|u_i|, it follows that
   (1−t²/2) C ⊂ (ΠY_t)/4 ⊂ C.
Therefore |(ΠY_t)/4|≤|C|, and its polar has volume at most (1−t²/2)^{-3}|C°|. At t=1/10 obtain
  M(I(B_t))/M(C) = M(ΠY_t)/M(C) ≤ (200/199)^3 < 5999/5800 = M(B_t)/M(C).
The rational comparison is checked by cross multiplication. This gives the complete original negative answer in a specific rational full-dimensional body. It does not rely on asymptotic or numerical evidence.

## Every dimension d≥3
Let C=[−1,1]^d, D₂=C∩{Σ|x_i|≤2}, and Y_t=(1−t)C+tD₂, B_t=Y_t° for t>0 small. Any u supported on at most two coordinates has h_{D₂}(u)=h_C(u). On the other hand h_{D₂}(1,…,1)=2<d. Hence support difference h_C−h_{D₂} is nonnegative everywhere and positive on an open spherical set. By Minkowski first variation,
  |Y_t|=|C|+t∫(h_{D₂}−h_C)dS_C+O(t²)=|C|+O(t²);
the coefficient vanishes since cube surface area measure is supported at axial normals. By polar radial integration and positivity of h_C on S^{d−1},
  |Y_t°|=|C°|+t∫_{S^{d−1}} (h_C−h_{D₂}) h_C^{−d−1}dσ+O(t²)=|C°|+ct+O(t²), c>0.
These expansions are uniform by compactness, and the volume polynomial gives the first remainder. So M(B_t)=M(C)+|C|ct+O(t²).

However ΠY_t differs from ΠC by O(t²) in Hausdorff distance. Here is a self-contained extrusion calculation. On u⊥ let p_i=P_{u⊥}e_i, so P C=Σ_i[−p_i,p_i]. Projection volumes of C+sD₂ are polynomial in s; the constant term is 2^{d−1}Σ_i|u_i|. The coefficient of s comes from choosing d−2 coordinate segments and the width of P D₂ in the complementary direction within u⊥. For a unit u, when i,j are the omitted coordinate indices, the projected parallelepiped volume is sqrt(u_i²+u_j²), by determinant of I−u_Iu_I^T. The complementary unit direction is (u_j e_i−u_i e_j)/sqrt(u_i²+u_j²), supported on precisely that pair. Thus the coefficient of s from this subset is 2^{d−1}(|u_i|+|u_j|); rank-deficient cases extend by continuity. The expansion follows directly by repeated extrusion V_m(A+[−p,p])=V_m(A)+2||p||V_{m−1}(proj A); all higher coefficients bounded uniformly because bodies and segments are uniformly bounded. Summing gives
   h_{Π(C+sD₂)}=(1+(d−1)s)h_{ΠC}+O(s²)
uniformly on the sphere. Put s=t/(1−t), multiply by (1−t)^{d−1} and observe exact cancellation of the linear term:
   h_{ΠY_t}=h_{ΠC}+O(t²).
Since ΠC=2^{d−1}C, the support comparison gives a two-sided homothetic sandwich (1−O(t²))ΠC⊂ΠY_t⊂(1+O(t²))ΠC. Taking volumes and reversed polar sandwiches,
  M(I(B_t))=M(ΠY_t)=M(C)+O(t²).
Combined with positive linear growth of M(B_t), this proves strict decrease for sufficiently small t>0 in every d≥3, and rational t gives rational polytopes. In d=2 projection-polar is rotated polar up to dilation and M is unchanged, as the source already says.

## Priority and exact scope
Direct primary problem and motivating interpretation verified. Targeted searches of modern literature with Thompson, volume product / Mahler product, Π polar, isoperimetrix, problem number and AIRR yield no exact contrary result; do not claim exhaustive firstness. Full official LTS 86454 rows SHA256 6916b7b41abe9dece37bf5318d0773f6670aa99cb8f3900c21df48dc6a07fb5f, exact aliases zero; raw main README667336 SHA256 f842854dc4b914cb60f7d7464c9348e69c0abe0c55b044e512415a67bb762daf no duplicates. This separate P6.5.5 question has common sparse-direction projection mechanism with our P6.2.1/6.2.2 freeze; it can be grouped in one note without counting independent proof mechanisms. Not a refutation of the Petty projection inequality, not a claim about eventual monotonicity, not the Busemann intersection map (P7.4.5). Independent root audit completed.




## AI Usage

OpenAI Dot developed the signed-permutation alignment lemma, projection variations and volume-product counterexamples, and screened primary and later literature.

## AI Reviewers

Separate OpenAI Dot review checked original Problems 6.2.1, 6.2.2 and 6.5.5, the Banach–Mazur alignment argument, projection coefficients, rational inequality and dimension dependence. No human or formal verification claimed.
