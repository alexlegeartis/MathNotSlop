# All deflations are infinite and flatten: Demaine et al. 2007 §7

**Primary.** Erik D. Demaine, Martin L. Demaine, Thomas Fevens, Antonio Mesa, Michael Soss, Diane L. Souvaine, Perouz Taslakian, and Godfried Toussaint, *Deflating the Pentagon*, KyotoCGGT 2007, LNCS 4535 (Springer, 2008), 56–67; [full author's manuscript](https://erikdemaine.org/papers/Deflation_KyotoCGGT2007/paper.pdf), [p. 67 / PDF p. 12, §7](https://erikdemaine.org/papers/Deflation_KyotoCGGT2007/paper.pdf#page=12). The exact question is existence of an n-gon, n ≥ 6, without straight vertices, with every maximal deflation sequence infinite and flat in the limit. The first question of [§6, printed p. 63 / PDF p. 8](https://erikdemaine.org/papers/Deflation_KyotoCGGT2007/paper.pdf#page=8) is the same existential question for n>4. The preceding statement [EuroCG short version, March 2007](https://erikdemaine.org/papers/Deflation_EuroCG2007/paper.pdf) p. 4 uses the same existential question.  We answer yes with n=6; do not assert all even n≥6, all polygons converge, or either computational question from §7. “Every sequence” means every maximally continued sequence of nontrivial inverse pocket flips; stopping voluntarily is not maximal.

**Conventions and source credit.** As in §1, a deflation is the inverse of an Erdős–Nagy pocket flip, with a lid line meeting the original boundary only in the two endpoints, a simple output, and the reflected chain in the inside of its new hull (except endpoints of the lid). For such an inverse the arcs of the input are strictly on opposite sides of the line: the unreflected arc lies on the inner side of the resulting lid, and the original position of the moved arc on the other. Directly, all arc vertices must have strict common sign on each arc; if both signs are the same, reflection places the moved arc alone in the opposite open half-plane, with a moved vertex extremal in the normal direction, not in the inside of the hull. A diagonal whose two arcs lie on opposite sides meets the boundary only at the endpoints; the segment joining them cuts the disk into its two polygonal lobes. If after a chosen reflection the new polygon is simple and moved internal vertices lie strictly inside the convex hull of the unreflected vertices, the lid remains a hull edge (all off-lid vertices are strictly on the same side), so the move is legal. Reflecting the other arc produces the global mirror of the same reflected vertex arrangement, so a self-crossing rules out both choices. Note the typo in the first description of step three in their Theorem 4 proof (printed p. 65 / PDF p. 10): it says line through v₂,v₃ while the actual proof on the following page and Fig. 6 use v₁,v₄. Our middle move is v₁v₄. This is the authors' own Theorem 4 / Fig. 6 family, not a new family; the new point is the exhaustive local exclusion of **every** competing move, not the existence of one good sequence. Their Fig. 5 double-quadrilateral examples and their Theorem 4 establish a chosen flat infinite branch; §7 explicitly leaves the arbitrary-choice property open. At p. 57 / PDF p. 2 introductory “only according to a specific deflation sequence” is a description of their selected sequence/general family, not a published proof of an available competing terminal sequence for this subfamily. We verify the desired universal property directly without depending on an interpretation of that sentence.

## Exact family and dynamics

Let a=9/25, b=16/25, L=5. For 0<θ sufficiently small set c=cosθ, H=sinθ, and h=H−sqrt(b²−(c−a)²). Since b=1−a and the radicand is (1−c)(2b−1+c), it is positive for small θ>0; h/H→1−sqrt b=1/5. Define state A(θ) by cyclically labeled vertices
(0,0), (c,H), (a,h), (L−a,h), (L−c,H), (L,0).
Side lengths cyclically are 1,b,L−2a,b,1,L. The left and right ear reflections are denoted 02 and 35, at lines through those two indices, reflecting the single vertex 1 or 4. The right-first state is a mirror of the left-first state B(θ) with label reversal i↔5−i. These reflections commute, since their lids' endpoints do not move. Let C(θ) follow both ears. The intended middle reflection 14 moves the chain through vertices 2 and 3, leaving 0,1,4,5 fixed.

In B the new angle at the left endpoint, measured between the base increasing x-axis and the vector to vertex 1, is θ′=2 arctan(h/a)−θ, since the ray to vertex 2 has angle arctan(h/a). Its asymptotic ratio θ′/θ is 2/(5a)−1=1/9; hence 0<θ′<θ/2 on some whole interval (0,δ). Thus C has v₁=(cosθ′,sinθ′) and its mirrored v₄, while v₂,v₃ have height h. The line 14 is horizontal and the middle reflection makes their common height h′=2 sinθ′−h. Since h′/θ→2/9−1/5=1/45 and (sinθ′−h′)/θ→1/5−1/9>0, h′ is positive and below sinθ′ for all sufficiently small θ. The reflection preserves |v₁−v₂|=b and retains the horizontal coordinate a of vertex 2. Consequently h′ is exactly the lower branch sinθ′−sqrt(b²−(cosθ′−a)²). The new state is A(θ′), not merely similar at leading order.

## Complete strict sign certificate

Apply an auxiliary, orientation-preserving coordinate change X=25x, Y=45y/sinθ. The limits of the three actual states as θ→0+ are the following rational templates, where X is common:
X=(0,25,9,116,100,125);
A: Y=(0,45,9,9,45,0);
B: Y=(0,5,9,9,45,0);
C: Y=(0,5,9,9,5,0).
For B, relative left height is sinθ′/sinθ→1/9; right is unchanged. C gives 1/9 on both. This change of coordinates preserves orientation and crossings. Although it is not a similarity, Euclidean reflection in the original coordinates through a line ij has transformed limit
(X_k,Y_k) ↦ (X_k, 2Y_i + 2(Y_j−Y_i)(X_k−X_i)/(X_j−X_i) − Y_k).
Indeed the original lid slope is m=(25 sinθ/45)(Y_j−Y_i)/(X_j−X_i)→0: the formula (x,y)↦(x+2m(y−l(x))/(1+m²), y−2(y−l(x))/(1+m²)) gives this limit directly, with all X_j−X_i≠0. For reflected templates one can clear the denominator f=X_j−X_i (positive for every diagonal considered below), multiplying Y by f and taking Y′_k=f(2Y_i−Y_k)+2(Y_j−Y_i)(X_k−X_i) for i<k<j, otherwise fY_k. A proper crossing computed in these limits persists for all sufficiently small θ because all four orientation tests have strict signs.

Let e_i be the directed side from i to i+1 cyclically. For a diagonal ij, i<j, the signs in the first column are signs of det(P_j−P_i,P_k−P_i) for i<k<j in cyclic order; the second uses the remaining k starting after j. A legal candidate must consist of identical signs in each column, opposite across columns. A pair (p,q) below certifies a proper crossing of e_p and e_q after reflecting the arc i,i+1,…,j; hence also after reflecting its complementary arc.

diagonal | A signs | B signs | C signs
02 | +/--- | -/--- | -/---
03 | ++/+- | ++/+- | ++/-- (2,5)
04 | ++-/- | -+-/- | +++/- (2,4)
13 | -/+-- | +/+-- | +/--- (1,5)
14 | --/-- | +-/-+ | ++/-- legal
15 | -++/- | +++/- (0,2) | +++/- (0,2)
24 | -/--+ | -/--- | +/--- (3,5)
25 | ++/-+ | ++/-- (2,5) | ++/-- (2,5)
35 | +/--- | +/--- legal | -/---

In A, 02 and 35 are legal; in B, 35 is the only one left; in C, 14 is the only one left. For independent exact replay, here are witness orientation quadruples in the order det(e_p,start(e_q)), det(e_p,end(e_q)), det(e_q,start(e_p)), det(e_q,end(e_p)), with the reflected Y cleared as above:
B15: (2000,−78250,−37450,42800).
B25: (111708,−129042,−130500,110250).
C03: (−129042,111708,110250,−130500).
C04: (42800,−37450,−78250,2000).
C13: (56480,−5020,−56875,4625).
C15: (2000,−78250,−37450,42800).
C24: (−5020,56480,4625,−56875).
C25: (111708,−129042,−130500,110250).

For completeness each A,B,C template is strictly simple. For the nine nonadjacent side pairs in the above displayed diagonal order, the following symbols exhibit two vertices on a common strict side of the other side's line: +/− mean both endpoints of the second side are respectively on the positive/negative side of the first oriented side; p/m mean both endpoints of the first on the positive/negative side of the second. Their sequences are
A: (−,−,−,+,+,m,m,−,m);
B: (m,p,m,−,−,m,m,−,m);
C: (m,−,−,−,−,m,−,−,m).
The six consecutive-triple determinants, with the middle vertex i=0,…,5, are respectively
A: (−5625,−180,3852,3852,−180,−5625);
B: (−625,180,−428,3852,−180,−5625);
C: (−625,180,−428,−428,180,−625).
Hence for all sufficiently small θ the actual six sides form simple polygons and no vertex is straight. The other B is covered by symmetry. For the intended ear 02 in A, the reflected vertex 1 in B lies strictly inside triangle (0,4,5) of B. For ear 35 from B, the reflected vertex 4 in C lies strictly inside triangle (0,3,5) of C. For middle 14 from C, the reflected vertices 2,3 are strictly inside the triangles (0,1,5) and (0,4,5), respectively, at the transformed limit after 14 (same X and Y=(0,5,1,1,5,0)). These strict containments immediately follow by the integer coordinates. In each case the output is simple (A′ exact, or B,C), the arcs were strictly on opposite sides, and all other vertices lie strictly on the one side of the lid in the result, so the move is legal in the exact pocket sense. The alternative reflection in these same lines is not a legal inverse: the other arc contains v₀ or v₅ as an internal vertex, an extreme point (unique smallest/largest X at that stage after the intended reflection), so after global reflection it is an extreme internal vertex of the putative moved arc, not inside its hull. This also fixes base endpoints in every legal move.

All statements use finitely many strict tests and hold on a common nonempty interval 0<θ<δ, with 0<θ′<θ/2. Thus every maximal play, regardless of the choice of first ear in each block, completes indefinitely many blocks of two ears then the middle, and the remaining angle decays geometrically. All states converge in the fixed plane, with no need to normalize positions: both horizontal base endpoints are fixed and as θ→0 their complete label limits are (0,0),(1,0),(9/25,0),(116/25,0),(4,0),(5,0). This is flat and has positive-length edges; the initial hexagon has no straight vertices. QED.

The original family and selected infinite branch are credited to Demaine et al. Hubard–Taslakian (2010) proved convergence of each infinite sequence and remarked that earlier examples admit finite sequences; the all-choices question remains explicitly open in Demaine's Fall 2010 lecture 21. The certificate establishes the stronger universal property for the specified near-flat subfamily. Research led by OpenAI Dot (Astra 6.2), independent root mathematical audit passed. No external or formal verification.
