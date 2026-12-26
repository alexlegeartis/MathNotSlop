# Sharp mixed-volume asymmetry with two symmetric parameters in four dimensions

This proves the sharp constant in the single historical question stated in the Remark following Corollary 5.4, distinct from Conjecture 6.1 of the same paper. Independent mathematical and primary-source review passed on 26 December 2026. A targeted priority review found no exact earlier answer; absolute precedent is not asserted.

## Exact source and scope

Károly Böröczky, Jr., “Around the Rogers-Shepard inequality,” Mathematica Pannonica 7/1 (1996), 113–130, received November 1994. Primary publisher PDF, visually checked title and exact remark: https://mathematica-pannonica.ttk.pte.hu/articles/mp07-1/mp07-1-113-130.pdf#page=11 (printed p.123).

In Prop.5.3 and Cor.5.4, for n<d/2, given n centrally symmetric compact convex sets K_1,...,K_n and arbitrary convex bodies C_{n+1},...,C_{d-1},C, the optimal inequality is V(K_1,...,K_n,C_{n+1},...,C_{d-1},−C)≤d V(K_1,...,K_n,C_{n+1},...,C_{d-1},C). By the elementary inclusion −C⊂q(C)C after translation and q(C)≤d, the upper bound d itself needs no restriction on n. The remark immediately afterward says the n<d/2 condition is needed for sharpness, notes n=d−1 gives ratio 1, and in d=4,n=2 proposes the value at C=C_3 a 4-simplex centered at the origin and K_1=K_2=C∩(−C). Exact short wording (typographical “cast” retained): “This cast is a candidate to be the optimal one”. It gives its value 3.2. We disprove this conjectural optimality and determine the exact sharp constant, 4. We also disprove necessity of n<d/2 for sharpness in this four-dimensional case. The latter follows from the same sharpness result. No statement about all other d,n, nor the variant constraining K_1=K_2.

## Theorem

For centrally symmetric full-dimensional convex bodies K_1,K_2 in Euclidean four-space and arbitrary convex bodies C_3,C, the optimal universal constant in

V(K_1,K_2,C_3,−C) ≤ M V(K_1,K_2,C_3,C)

is M=4. In fact C_3=C can be required to be a simplex. For rational 0<ε<1 there are explicit centrally symmetric rational polytopes K(b),K(c) with ratio

R(ε)= 4−20(2ε−ε²)/(24+2ε−ε²).

This increases to 4 as ε↓0, and ε=1/2 gives exactly 112/33>16/5. If lower-dimensional compact convex sets are admitted (as in the source), ε=0 attains 4 with positive denominator.

The universal upper bound is the classical Minkowski asymmetry bound −C⊂4C+a and mixed-volume monotonicity/translation invariance, already used in Prop.5.3. We only establish sharpness, not a classification of all equality cases with nondegenerate parameters.

## Coordinate model

Work in Euclidean four-space H={x∈R^5: ∑x_i=0}. Set
C=conv{e_i−1/5⋅1: i=1,...,5}.
For a positive vector b=(b_i) with total B=∑b_i and strict pair condition b_i+b_j<B/2 for i≠j, let K(b)={x∈H: |x_i|≤b_i}. This is a centrally symmetric polytope with nonempty interior in H. Use another such c with total D=∑c_i. Write b(S)=∑_{i∈S}b_i, c(S) similarly, and u_S=1_S−(|S|/5)1; ||u_S||²=|S|(5−|S|)/5. For S nonempty proper,
h_{K(b)}(u_S)=min{b(S),B−b(S)}.
Indeed it is the maximum of ∑_{i∈S}x_i subject to the capacity bounds and zero total; every value in [−b(S),b(S)] and its complementary interval is realizable by coordinates.

We compute exactly
A=V_4(K(b),K(c),C,C)=√5 BD/24,
N=V_4(K(b),K(c),C,−C)= (√5/6)∑_{|S|=2}c(S)(B−2b(S)).
It follows that
N/A=8−24⟨b,c⟩/(BD).
Here ∑_{|S|=2} c(S)=4D and ∑_{|S|=2} b(S)c(S)=3⟨b,c⟩+BD (each diagonal pair occurs four times and each distinct ordered pair once).

### Mixed face formula used in both computations

For four polytopes P_1,P_2,P_3,Q, 
V_4(P_1,P_2,P_3,Q)=(1/4)∑_{\nu} h_Q(ν)V_3(F_{P_1}(ν),F_{P_2}(ν),F_{P_3}(ν)),
where ν unit outer normal, faces are translated to ν^⊥, and the sum consists of the finite nonzero mixed-face terms. This is the standard source Eq.(3), printed p.115. Mixed three-volume is zero if any input is a point, or if the sum of the direction spaces of a subset of k inputs has dimension <k. The latter follows from the volume polynomial (classical essentiality criterion). Orthogonal product factorization: if two operands lie in a two-plane and the third is a segment in its orthogonal line, V_3=⅓ times two-dimensional mixed area times the segment length; direct expansion of product volumes proves it.

### Denominator A

Apply the mixed face formula to P_1=K(b), P_2=P_3=C, Q=K(c). Represent ν by a vector u∈H, and let S be its set of maximal coordinates. Then F_C(u) is a translated coordinate simplex Δ_S of dimension |S|−1. If |S|≤2, two copies of that face lie in dimension ≤1, so the mixed volume is zero. If |S|=3, the complementary two coordinates can simultaneously be fixed at −b_i with the remaining three having sum b(S^c) and respecting their bounds, since b(S^c)<B/2. Maximizing ⟨u,x⟩ forces this: subtract the common maximal coordinate of u, leaving strictly negative coefficients at precisely the complementary coordinates. Therefore F_{K(b)}(u) lies parallel to the same two-dimensional coordinate subspace as F_C(u); all three faces span at most dimension 2, so the mixed volume is zero. If |S|=4, u is a positive multiple of u_S, with missing index j. The sole complement coordinate is −b_j. The face F_{K(b)} is the four-coordinate box slice with ∑_{i∈S} x_i=b_j. For each i∈S, its minimum x_i=−b_i is attained: the required sum of the other three coordinates is b_j+b_i, and their total positive capacity B−b_j−b_i exceeds this by the pair condition. The minimum cannot be smaller. Thus the translated affine tetrahedron Δ_S of total coordinate sum 1 has the same facet-normal support values on this face as on the enclosing translated tetrahedron {x_i≥−b_i for i∈S, sum x_i=b_j}. The enclosing tetrahedron is homothetic to Δ_S with ratio B.

For any tetrahedron T in its three-plane, V_3(T,T,L) is the surface-area-weighted sum of h_L at its four facet normals divided by 3. Consequently 
V_3(F_C,F_C,F_{K(b)})=B Vol_3(Δ_S)=B/3
(the coordinate tetrahedron has volume √4/3!=1/3).
Here h_{K(c)}(u_S)=c_j, norm ||u_S||=2/√5. Summing over five j gives A=(1/4)(B/3)(√5/2)D=√5 BD/24.

### Numerator N

Apply the mixed face formula to P_1=K(b), P_2=C, P_3=−C, Q=K(c). The maximal and minimal coordinate sets S,T of u must each contain at least two indices, or one of F_C,F_{−C} is a point. If they each contain exactly two and leave one strictly intermediate index j, the K(b) support point is unique. Indeed set x_i=b_i for i∈S, x_i=−b_i for i∈T, x_j=b(T)−b(S). This is feasible because |b(T)−b(S)|<b_j, equivalent to each pair capacity being <B/2. Subtract the intermediate coefficient of u; every remaining coordinate must saturate its designated upper/lower bound. Then F_{K(b)} is a point and the mixed term is zero. Therefore only two-level u=±u_S with |S|=2 can contribute.

For two-element S, set t=B−2b(S)>0. Then all x_i (i∈S) are b_i and the complementary three coordinates are x_i=−b_i+y_i with y_i≥0, ∑_{i∈S^c}y_i=t. The upper constraints y_i≤2b_i are redundant since t<2min_{i∈S^c} b_i: for any such i, the remaining two indices form another pair R with b(R)<B/2, and B−2b(S)−2b_i=2b(R)−B<0. Thus F_{K(b)} is a translate of tΔ_{S^c}. F_C is a translated segment Δ_S of length √2; F_{−C} is a translate of −Δ_{S^c}. Their direction spaces are orthogonal. Since the coordinate triangle has area √3/2 and V_2(Δ,−Δ)=2Area(Δ)=√3 (elementary triangle difference-body area, or source Eq.(2)), mixed factorization gives
V_3(F_{K(b)},F_C,F_{−C})=t√6/3.
At −u_S the value is identical, by reflection and swapping C with −C; K(b) is symmetric. At both normals h_{K(c)}=c(S)/||u_S||, where ||u_S||=√(6/5). Therefore the two contributions together are (√5/6)c(S)t, proving the formula for N.

### Sharp family

Take b=(1,1,1,1,ε), c=(1,1,1,1,2−ε) for 0<ε<1. Then B=4+ε, D=6−ε, all coordinates positive, top pair sums are respectively 2 and 3−ε, strictly less than B/2 and D/2. Our ratio formula applies. Write w=2ε−ε², so BD=24+w and ⟨b,c⟩=4+w. Hence R=8−24(4+w)/(24+w)=4−20w/(24+w). At ε=1/2 this is 112/33, which strictly exceeds 16/5 since 560>528. As ε↓0 the value tends to 4. Hausdorff continuity of mixed volumes and the positive denominator limit √5 identify the endpoint at ε=0 (K(b) has lower dimension 3; K(c) full dimension). The same formula with b=c constant gives 16/5, exactly the source's candidate.

## Prior and scope

- Classical Minkowski asymmetry upper bound and Eq.(3) face formula are source ingredients; no claim to a new upper bound.
- Exact problem source and 1996 date verified visually, including the conjectural wording. The earlier MathNotSlop note on Conjecture 6.1 only uses one symmetric parameter and expressly does not address other questions of this source. https://github.com/alexlegeartis/MathNotSlop/tree/main/results/convex-geometry-and-geometric-probability/boroczky-mixed-rogers-shephard-sharp/
- Targeted literature and archive search did not identify a direct later resolution. Artstein-Avidan–Chor–Ostrover, [arXiv:2612.40030](https://arxiv.org/pdf/2612.40030#page=10), Theorem 1.1 and Corollary 4.2, gives sharp unrestricted mixed-volume upper bounds; one reflected argument yields the known upper constant d without the two symmetry restrictions. Its common-simplex sharpness witness is distinct.
- The Remark posits candidate optimality of the specified family, rather than a numbered conjecture. The exact result is limited to this d=4, n=2 question; no general n,d claim.

**AI Usage:** OpenAI Dot independently developed the construction and mixed-volume proof and prepared the note. **AI Reviewers:** An independent OpenAI Dot root reviewer checked the source, mixed face classification and exact constants. A separate agent screened literature and answer archives. No human verification or Lean formalization claimed. 

Part of [SLOP](https://mathnotslop.github.io/overview/).
