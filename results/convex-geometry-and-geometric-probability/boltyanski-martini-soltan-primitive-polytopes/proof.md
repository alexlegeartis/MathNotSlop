# No vertex bound for primitively illuminated polytopes (1999)

Research led by OpenAI Dot. Independent coordinating OpenAI Dot mathematical review passed the source scope and all proof steps. The original question and the full proof are given below.

## Exact historical question and scope

V. G. Boltyanski, H. Martini and V. Soltan, *On Grünbaum's Conjecture about Inner Illumination of Convex Bodies*, Discrete Comput. Geom. 22 (1999), 403–410, DOI [10.1007/PL00009468](https://doi.org/10.1007/PL00009468), Section 2 end, printed p.405, original Problem. Asks whether for every dimension d there exists a finite least k(d) bounding the number of vertices of any convex d-polytope primitively illuminated from within by its vertex set. Publisher PDF https://link.springer.com/content/pdf/10.1007/PL00009468.pdf#page=3 (direct extraction currently HTTP503; indexed page 3 of the same original fulltext available via https://scispace.com/pdf/on-grunbaum-s-conjecture-about-inner-illumination-of-convex-mngk74yrce.pdf#page=3, exact problem and preceding lower-bound lemma visible). Martini–Soltan, *Combinatorial problems on the illumination of convex bodies*, Aequationes Math. 57 (1999), 121–152, pp139–140, explicitly restate this as a problem and give m(1)=2,m(2)=4,m(3)=8; indexed full journal PDF https://citeseerx.ist.psu.edu/document?doi=6da1901c20467c5169499c08438cf0f37b3aec47&repid=rep1&type=pdf#page=19. They distinguish Grünbaum's old conjecture (arbitrary primitive subset, already refuted by their earlier spindle constructions in d≥4) from this separate all-vertices polytope problem.

A further explicit source: Axel Werner, *Incidence Graphs and Unneighborly Polytopes*, PhD dissertation, TU Berlin, 2009, Definition 9.1.6 and Question 9.1.7, printed p.160 https://d-nb.info/994563116/34#page=174; entire PDF successfully downloaded and pdftotext inspected. Werner asks, “Is there a bound on the number of vertices of a primitively illuminated d-polytope?” and states equivalence to the inner-diagonal graph being a perfect matching; preceding/later material concerns minimal illuminated polytopes, not this maximum question. His remark known cube example 2^d and no larger known example is verified by web fulltext (PDF text extractor suppresses superscript).

Here we refute a dimension-only bound for every fixed d≥16. No claim in dimensions 4–15 or that 16 is sharp. The universal yes/no existence of the function k(d) is answered negatively. We prove stronger: in each of these fixed dimensions and for each integer M≥1, there is a d-polytope with exactly 2dM vertices and the skeleton equal to the complete graph minus a perfect matching. Every missing pair is an inner diagonal. Thus all actual vertices, not a selected subset or extra spindle points, are crucially covered.

## Definitions and graph equivalence

A boundary point y illuminates x from within if the open segment (x,y) is contained in the interior. For a full-dimensional polytope, a pair of boundary points has interior open segment iff they do not belong to a common facet: the inequalities of every facet become strict in their open convex combinations iff not both endpoints saturate any one inequality.

A set of vertices illuminating every vertex also illuminates every boundary point: write x as convex combination of vertices, choose one v with positive coefficient, and take a vertex y illuminating v. A facet containing x necessarily contains v, hence cannot contain y. Thus (x,y) is interior and x≠y. Conversely illuminating the boundary implies illuminating all vertices. If the inner-diagonal graph is a perfect matching then all vertices illuminate the polytope and removing any one leaves its uniquely matched partner unilluminated. This is primitive illumination in exact original sense. Conversely a primitive all-vertex illumination implies a perfect matching: if any v had no neighbor it would not be illuminated, while for every v necessity of v supplies a degree-one neighbor; a degree-one vertex must itself have a degree-one neighbor, necessarily v, so all vertices have degree one. (Only the forward direction needed.)

## 1. Finite common support code

Fix d≥16 and write k=d−8≥8. In R^k take d unit directions w_1,...,w_d: the k standard basis vectors E and eight Walsh–Hadamard unit directions H in the first eight coordinates, zero in the remaining coordinates. Explicitly H indexed by b∈{0,1}³ with coordinate a∈{0,1}³ equal to (-1)^{a·b}/√8. Each of E, H is an orthonormal family. For vectors in opposite families absolute inner product is at most c=1/√8<1/2. All 2d signed vectors are distinct; H vectors cannot equal ±standard directions because their first eight coordinates are all nonzero.

For any distinct signed codewords u=σw_l and v=τw_r that are not negatives, the functional u+v has its maximum over the signed code set exactly at u and v, where the common value is 1+u·v. Indeed:
- If u,v come from the same orthonormal family (necessarily different underlying directions), this value is 1; other signed vectors in that family give either 0 or −1, and those in the other family give at most 2c<1.
- If u,v come from different families, the common value is ≥1−c>c. A signed codeword from either family different from both and not their negative has dot product at most c with u+v (orthogonal to the corresponding selected one). Their negatives have strictly negative value. Thus again strict maximum only at u,v.
This proves a centrally symmetric 2-neighborly projected code, not an appeal to a general existence theorem.

Independently fix planar unit vectors v_l=(cos((l−1)π/d), sin((l−1)π/d)), l=1,...,d. The 2d signed vectors are the vertices of a regular 2d-gon. For any signed vector v in this set the functional v uniquely maximizes at itself, with inner product 1.

## 2. A finite ideal configuration with all required strict edges

Use ambient orthogonal direct sum R^d=R⁴⊕R²⊕R²⊕R^k. Choose distinct t_i=i, i=1,...,M. Put p_i=(t_i,t_i²,t_i³,t_i⁴;0;0;0). Define a_{il}=(0⁴; v_l; t_i v_l; w_l). For a single small ε>0 to be chosen, let the ideal configuration consist of
    X_{ilσ}=p_i+εσ a_{il}, σ∈{−1,+1}.
There are 2dM distinct points because blocks have different first four coordinates and the planar signed code is distinct within each block. Prescribe matched pairs (X_{il+},X_{il−}); we first expose every other pair as an exact two-point face of the ideal finite set's convex hull.

**Same block, nonmatched pair.** Fix X_{ilσ},X_{irτ} with l≠r. Use a linear functional on the first four coordinates whose value on p_j is g(t_j) plus fixed constant, where g(t)=−(t−t_i)² (omit the constant term; this doesn't affect comparisons). Take its direct sum with zero on the two auxiliary planes and with signed common-code functional σw_l+τw_r on R^k. Among block i, the preceding code lemma gives exact maximizers the selected pair, with identical score. For j≠i the unperturbed base score has a fixed positive gap; since finitely many code contributions are bounded, sufficiently small ε preserves that the selected pair strictly dominates all other blocks.

**Different blocks.** Fix X_{ilσ},X_{jrτ}, i≠j, and denote v=σv_l, v'=τv_r. Use base polynomial g(t)=−(t−t_i)²(t−t_j)² (degree 4, omit the constant term), with equal maximum at t_i,t_j and strict gap at every other t_h. Choose vectors B,C∈R² solving
    B+t_i C=v, B+t_j C=v',
which is possible uniquely since t_i≠t_j (explicit C=(v'−v)/(t_j−t_i), B=v−t_i C).
Use auxiliary functional (B,C), and zero common-code functional. On block i the nonconstant local score is ε⟨v, signed v_l⟩; on block j it is ε⟨v', signed v_r⟩. Each chosen vertex uniquely maximizes within its block, and both local max values equal ε. They therefore tie exactly. All other blocks have strict base gap; as before, sufficiently small ε defeats all their bounded local scores.

There are only finitely many nonmatched pairs for given M and d. Select a common ε>0 satisfying all the finitely many strict gap conditions. It follows that for each desired pair a fixed nonzero linear functional L has equal scores on precisely the two chosen ideal points and strictly greater scores there than at every other point. Thus its exposed face is their edge, and each point is a vertex because it is an endpoint of at least one such edge. (Even M=1 there are 2d−2 other nonmatched points per point.) This argument never asserts that ideal opposite pairs already lie in the interior.

## 3. Perturbation to full-dimensional matched blocks

For each i, perturb the ordered tuple (a_{i1},...,a_{id}) to a tuple (b_{i1},...,b_{id}) of independent vectors, arbitrarily close in the full ambient R^d. Invertible d×d matrices are dense because det is a nonzero polynomial. For an explicit one-parameter option let A_i have columns a_il, set B_i=A_i+δ I_d (using the ambient standard basis), and avoid the finitely many roots of the monic polynomial det(A_i+δ I_d); a single sufficiently small positive δ works for all i. Replace X_{ilσ} by Y_{ilσ}=p_i+εσ b_il, and let P be their convex hull.

All exact two-point exposures from step 2 survive simultaneously under sufficiently small perturbations, despite the old ties. Here is the full stability argument. If ideal selected pair has distinct positions x,z and old exposing vector L with L·(x−z)=0, write their perturbed locations x',z'. For sufficiently small perturbations x'≠z'. Correct the functional to
    L'=L−[L·(x'−z')/||x'−z'||²](x'−z').
Then L'→L, remains nonzero, and gives equality on precisely the selected pair because all finitely many strict comparisons persist by continuity. The finite family of edges has a common small neighborhood on which this reasoning works. Preserve distinctness of all points as well (finite positive separation). With δ chosen sufficiently small and away from determinant roots, all edges survive. Every Y point is therefore a genuine vertex of P, and there are no other vertices since P is the convex hull of these finitely many points.

On the other hand, each block conv{p_i±εb_il:l=1,...,d} is an affine image of a full-dimensional standard d-cross-polytope, so p_i is in its ordinary interior. Hence every matched segment [Y_{il+},Y_{il−}] has interior midpoint p_i in int P. Its whole open segment is interior to P: any point in either open half is a nontrivial convex combination of p_i and an endpoint, and mixing a ball around p_i with the endpoint gives an interior ball. Thus exactly the prescribed pairs are inner diagonals, while every other pair is an exposed edge (in particular, not an inner diagonal). P is full-dimensional for any M≥1.

We obtain arbitrarily large vertex sets in each fixed d≥16, with every vertex primitive (exactly one other vertex illuminates it), as required.


## Related work
See the original Lemma 3 and Theorem 1 for the prior moment-curve and arbitrary boundary-set spindle construction; the all-vertices question is distinct. The 1999 authors' survey and Werner 2009 restate it explicitly. No absolute historical firstness or smallest-dimension claim is made.
