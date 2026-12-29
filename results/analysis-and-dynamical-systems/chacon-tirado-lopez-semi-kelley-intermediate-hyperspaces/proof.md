# No semi-Kelley intermediate hyperspace for the doubled spiral (2021)

Alexey Kravatskiy

## Original questions and definitions

[Chacón-Tirado and López (2021), Questions 4.4 and 4.7, p. 256](https://www.fcfm.buap.mx/assets/docs/publicaciones/articulos/mat/ChaconTirado-et_al-2021.pdf#page=17), [DOI 10.25071/a3aeb521](https://doi.org/10.25071/a3aeb521), ask whether every Kelley continuum X admits a semi-Kelley continuum H(X) with C(X) ⊆ H(X) ⊆ 2^X, and whether the full hyperspace 2^X of the specified 2017 example is semi-Kelley. Theorem 4.2 of their paper had established that existence of such an intermediate semi-Kelley space implies that X is Kelley.

Here a continuum is a nondegenerate compact connected Hausdorff space. The Vietoris hyperspace 2^X consists of nonempty closed sets, and C(X) of connected members, including singletons. A compact metric continuum is Kelley if, for every sequence p_j→p and subcontinuum A containing p, there are subcontinua A_j containing p_j converging to A in the Hausdorff metric.

The [source's Definitions 3.1 and 3.15, pp. 246 and 250](https://www.fcfm.buap.mx/assets/docs/publicaciones/articulos/mat/ChaconTirado-et_al-2021.pdf#page=7) use the following exact criterion. For any open U⊂C(Y), let F(U)={D∈C(Y): D⊆E for some E∈U}. A subcontinuum M⊆K∈C(Y) is a Hausdorff maximal limit continuum in K if, for each L∈C(Y) with M⊊L⊆K, some open neighborhood U of L in C(Y) has F(U) not a neighborhood of M. The continuum Y is semi-Kelley when any two such maximal limit continua in a single K are comparable by inclusion.

## Theorem

Let X be exactly the continuum in Castañeda-Alvarado–Vidal-Escobar 2017 Example2.1. Then X has the property of Kelley, and **every** continuum Y satisfying C(X) ⊆ Y ⊆ 2^X, with the inherited Vietoris topology, fails the property of semi-Kelley. In particular this holds also for either endpoint. Thus the counterexample works regardless of whether the source's inclusion signs are interpreted strictly or non-strictly.

## Proof

Write points in polar coordinates, and angles modulo 2π unless an unwrapped parameter is explicitly used. The continuum of [Castañeda-Alvarado and Vidal-Escobar, Example 2.1, p. 361](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc1703/castaned.pdf#page=3) consists of:
- limit circles R={r=1} and S={r=3};
- outer-side circles R_m={r=1+1/(2πm)} and S_m={r=3−1/(2πm)}, m≥1;
- four spirals P_R(t)=(1+1/t,t), I_R(t)=(1−1/t,t), P_S(t)=(3−1/t,t), I_S(t)=(3+1/t,t), t≥2π, where P denotes the spiral toward the intervening annulus, I the opposite spiral;
- the joining arc Λ between p_1=(1+1/(2π),0) and q_1=(3−1/(2π),0), whose radial coordinate varies between the endpoint radii, meeting the two copies only at these endpoints. Explicitly it is the source's polar arc r=3−1/(2π)+(1−2π)φ/(2π²), 0≤φ≤2π. All other components of the first copy have radius ≤1+1/(2π), and all of the second have radius ≥3−1/(2π).
This is precisely that example, whose Kelley property is established in [Theorem 2.2(1), pp. 363–364](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc1703/castaned.pdf#page=5) of the 2017 paper. Reflection of the radial coordinate r↦4−r interchanges the R and S structures. The joining arc need not be invariant; its only properties used below are those just stated.

Use the Euclidean metric on X, the induced Hausdorff metric d_H on 2^X and its restriction to Y, and the next Hausdorff metric D_H on C(Y). All are compact metric where appropriate. Denote by θ:X→S¹ the ordinary continuous angular map (no origin belongs to X). Equip S¹ with angular distance in [0,π]. Fix ℓ=π/6 and η=ℓ/10. The argument works with any positive ℓ sufficiently less than π.

### 1. A continuum of small arcs

Let M_R be the continuum of all circular arcs of R whose angle intervals are [a,a+ℓ], 0≤a≤2π−ℓ. It is the continuous image of that closed interval in C(X); it is nondegenerate and has no element crossing angle 0 in its interior.

For every m define the families A_m and B_m, each parametrized by 0≤a≤2π−ℓ:
A_m(a) = {(1+1/(2πm), v): a≤v≤a+ℓ};
B_m(a) = {P_R(t): 2πm+a≤t≤2πm+a+ℓ}.
Both are compact connected families of subcontinua of X. Their angular projections are precisely the length-ℓ arcs in the parameter interval. They converge uniformly in a to the corresponding M_R(a) as m→∞.

At a=0, A_m(0) and B_m(0) meet at p_m=(1+1/(2πm),0). At a=2π−ℓ, B_m(a) and A_{m+1}(a) meet at p_{m+1}. For each pair E,F just listed, join E to F in C(X) through their union using a path of subcontinua: add increasing initial portions of F starting from the shared endpoint while retaining E, then shrink E toward that endpoint while retaining F. (These are ordinary arc-parameter restrictions, all continuous in d_H.) Every member lies in E∪F and contains at least one of E,F. Its angular projection is exactly the same interval [0,ℓ] or [2π−ℓ,2π] shared by the two endpoint arcs. No connectedness beyond this pairwise construction is assumed.

Let K_R be the closure of the union of all A_m,B_m and these two joining paths for every m. The union is connected: the successive chain A_1→B_1→A_2→B_2→... connects its families. Its closure is compact connected in C(X). Finite portions of the chain are compact. As m→∞, all the A_m and B_m converge uniformly to the corresponding limit family, and each joining path converges uniformly to the common endpoint arc of M_R because its points lie in E∪F and contain E or F. Thus the closure adds exactly M_R. Every member in K_R projects by θ onto an angular interval [a,a+ℓ] in [0,2π]; every member not in M_R lies entirely at radii strictly greater than 1. In particular K_R∩2^R=M_R.

Repeat at S, replacing 1+1/t by 3−1/t, to obtain K_S with limit M_S (= identical angular arc family on S) and K_S∩2^S=M_S. Every member of K_S lies at radius near 3 (≥3−1/(2π)); all family projections have same form [a,a+ℓ].

A_1(0) at R and its counterpart A'_1(0) at S contain p_1 and q_1 respectively. Their union with Λ is a continuum J in the closed intervening annulus 1+1/(2π)≤r≤3−1/(2π). Join these two member continua to one another via J using order arcs, or explicitly via paths expanding along Λ and the two terminal arcs and then shrinking in reverse. This gives a compact connected family K_0 contained in C(J) intersecting K_R and K_S. The standard order-arc theorem (also stated in [the 2021 source, Theorem 2.2, pp. 243–244](https://www.fcfm.buap.mx/assets/docs/publicaciones/articulos/mat/ChaconTirado-et_al-2021.pdf#page=4)) suffices: for nested compact metric continua, the hyperspace has a continuous inclusion-increasing arc between them. We only need existence for these finite unions of arcs.

Set K=K_R∪K_0∪K_S. This is a compact connected nondegenerate subset of C(X), hence a subcontinuum of any intermediate Y. All elements of K_0 lie at distance bounded positively from both R and S in X. K∩2^R=M_R and K∩2^S=M_S. In particular M_R,M_S are disjoint subcontinua of K. Moreover K\K_R⊂K_0∪K_S, whose members all lie radially bounded away from R; analogous statement at S.

### 2. An angular center for arbitrary compact sets

An elementary lemma in angular distance. If E is a nonempty compact subset of S¹ having Hausdorff distance less than η from some full angular arc [a,a+ℓ] with 0≤a≤2π−ℓ, then there is a unique shortest closed circular arc containing E, of length at most ℓ+2η<π. To see it, lift E into the real interval [a−η,a+ℓ+η], of length less than π. Its minimum u and maximum v satisfy |u−a|≤η and |v−(a+ℓ)|≤η (closeness to the two endpoints). Therefore v−u≥ℓ−2η>0. The arc [u,v] is the unique shortest enclosing arc: u,v themselves lie in E, and the shorter circular arc between them is uniquely determined since their separation is strictly between 0 and π. Its midpoint c modulo 2π satisfies
a+ℓ/2−η ≤ c ≤ a+ℓ/2+η
in this lift. In particular the midpoint has a unique representative c(E) in [ℓ/2−η,2π−ℓ/2+η] ⊂ (0,2π).

The midpoint depends continuously on E within the indicated class of compacta. Indeed, around any E use a fixed open coordinate arc of length less than π containing its unique shortest arc, enlarging slightly if necessary. All sufficiently close E' in the class lie in that coordinate arc; their extrema in the coordinate are continuous in Hausdorff distance, and the midpoint representative avoids the cut angle 0. This proves continuity also if the angle support itself straddles the cut. For every e∈E the circular distance from e to c(E) is at most (ℓ+2η)/2<π/2. This lemma applies to disconnected E just as to intervals.

### 3. Clopen winding classes near K on the inner R spiral

Choose a positive number ε<1/(8π). For large integers n the compact interval of the inner spiral
J_n={I_R(t): 2πn−π ≤ t ≤ 2π(n+1)+π}
lies at Euclidean distance less than ε from R, since its radial difference is 1/t. Take n so large that the lower endpoint exceeds 2π. Its relative interior (the open t interval) is open in X: radius r<1 in X consists solely of I_R, and on that spiral t=1/(1−r) is a continuous coordinate. The same assertion holds with r>3 for I_S.

Choose δ>0 sufficiently small, once for all n, so that:
(i) δ<1/(8π), and if d_H(B,A)<δ then the angular projections satisfy d_H(θ[B],θ[A])<η; this follows from uniform continuity of θ on compact X;
(ii) for a compact B contained in J_n for all sufficiently large n, any A∈K with d_H(A,B)<δ lies in K_R. This follows from the uniform radial gap ≥1/(2π) between R and all members of K_0 ∪ K_S, and from B⊂J_n within ε of R. The analogous condition holds for S. Thus for all such B in the open neighborhood
V={B∈2^X: inf_{A∈K} d_H(B,A)<δ}
the center c(θ[B]) of §2 is well-defined and continuous in B among B⊂J_n. Write c(B) for this number.

For every large n define the following subset of V:
W_n={B∈V: B⊂J_n and, for every point b∈B, |t(b)−2πn−c(B)|<π}.
This requirement says all points of B have the same winding integer n relative to the center of their angular support. No connectedness requirement is imposed on B.

**W_n is both closed and open relative to V.** First, every b∈B∈W_n has |t(b)−2πn−c(B)|≤(ℓ+2η)/2<π/2, by the angular-support lemma and the selected unique real lift inside (−π,π). Since 0<c(B)<2π, the entire B lies in the relative interior of J_n, in fact with uniform slack from the band endpoints. Suppose B_j∈W_n converges in d_H to B∈V. Each B_j⊂J_n, which is compact, so B⊂J_n. The angular-center continuity and continuity of t on J_n give for every b∈B the same inequality ≤(ℓ+2η)/2 (choose approximating b_j∈B_j); hence B∈W_n. This proves relative closedness.

For openness at B∈W_n, the compactum B lies in the open interior of J_n in X. Any sufficiently Hausdorff-close B' lies in that interior, and if B'∈V its angular center is well-defined and close to c(B). The coordinate t is uniformly continuous on J_n. Thus for all b'∈B' the strict inequalities |t(b')−2πn−c(B')|<π persist, using the earlier uniform π/2 slack. This proves openness. Importantly, the proof never treats B as a connected set or as an arc; only the connectedness of a subsequent family of such compacta is needed.

Now define
M_{R,n}={ {I_R(t): 2πn+a≤t≤2πn+a+ℓ} : 0≤a≤2π−ℓ }.
This is a nondegenerate compact connected family in C(X). Its members converge uniformly to the corresponding M_R(a), so D_H(M_{R,n},M_R)→0. For every sufficiently large n it is contained in V, and each of its members lies in J_n and has center c=a+ℓ/2 with |t−2πn−c|≤ℓ/2<π. Hence M_{R,n}⊂W_n.

Every connected subset D of V meeting M_{R,n} is contained in W_n: otherwise the nonempty intersection D∩W_n and its complement in D give a separation. In particular every subcontinuum of Y contained in V and containing M_{R,n} is trapped on the bounded nth inner spiral strip. For all its members B we have B⊂J_n, so
d_H(B,θ_R[B]) ≤ sup_{t≥2πn−π} 1/t →0
uniformly, where θ_R maps each point to the point of R with the same angle. The map is used only for this distance estimate. Thus any limit of such trapped families lies in 2^R (each individual limit element does). The analogous construction at S gives disjoint families M_{S,n}→M_S and likewise a clopen trap converging toward 2^S.

### 4. Exact Hausdorff maximality in each intermediate Y

Fix any continuum Y with C(X)⊆Y⊆2^X. Every M_{R,n} and K is a subcontinuum of Y. Let L be a subcontinuum of K strictly containing M_R. It contains some B∈L\M_R. Since K∩2^R=M_R, B is not contained in R; choose b∈B\R, and let d=dist(b,R)>0.

Let U be the open D_H-ball in C(Y) about L, of radius less than min(δ/2,d/4). If D∈U then every member of D is within δ/2 of some member of L⊂K, hence D⊂V. Also there is a member B'∈D with d_H(B,B')<d/4. For sufficiently large n, if such D contained M_{R,n}, connectedness and the clopen trap imply every member of D, including B', lies entirely in J_n; all points in J_n have distance <d/4 from R. But b has distance d from R, so dist(b,B')>3d/4, contrary to d_H(B,B')<d/4. Consequently, for every sufficiently large n, no D∈U contains M_{R,n}. Since M_{R,n}→M_R in C(Y), the set F(U) in Definition 3.1 is not a neighborhood of M_R. This proves directly that M_R is a Hausdorff maximal limit continuum in K. 

The same proof with S gives M_S Hausdorff maximal in K. They are nonempty disjoint, hence incomparable. Definition 3.15 proves Y not semi-Kelley. The proof holds unchanged if Y=C(X), if Y=2^X, or any intermediate continuum, proving the theorem and both precise original negative answers.


## Related work and scope

The circle-and-spiral construction is credited to the Charatoniks' [*Property of Kelley for the cartesian products and hyperspaces* (2008; electronically published 25 September 2007)](https://doi.org/10.1090/S0002-9939-07-08650-9). The article concerns ordinary Kelley failure, and [the institutional record](https://scholarsmine.mst.edu/math_stat_facwork/647/) confirms its abstract. The full binary was not accessible; the indexed primary text and the explicit reference [4] at the start of [the 2017 Example 2.1](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc1703/castaned.pdf#page=3) establish the attribution.

The Charatoniks' [1998 Example 4.3, pp. 81–82](http://topology.nipissingu.ca/tp/reprints/v23/tp23106.pdf#page=15) already supplies a different Kelley continuum whose full hyperspace is not semi-Kelley; its witnesses are disconnected pairs from oppositely winding spirals and need not lie in every intermediate hyperspace containing C(X). [Castañeda-Alvarado and Vidal-Escobar (2017), Theorem 2.2](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc1703/castaned.pdf#page=5) supply the exact doubled example, its Kelley property, its non-semi-Kelley subcontinuum hyperspace, and the earlier Whitney-level chain. [Illanes (2021), Theorem 2.1](https://doi.org/10.4064/cm8053-11-2019) gives an equivalent non-semi-Kelley criterion via components of closures of neighborhoods; the proof above uses the original Hausdorff maximal-limit-continuum definition directly.

The contribution is the clopen winding trap on all nonempty compact sets, with witness families in C(X). It resolves the one linked Q4.4/Q4.7 family for the specified 2017 continuum, including both endpoints and every intermediate continuum. It does not settle the general Questions 4.5 or 4.6 or claim priority for a Kelley continuum whose full hyperspace is not semi-Kelley in general.

## AI Usage

An OpenAI research agent derived the fixed-angle chain and clopen winding-class argument, checked the historical questions, and investigated the related literature.

## AI Reviewers

Two independent OpenAI Dot agents checked the mathematical proof, precise source formulations and geometry, and relevant literature. The second review was blind to the first review's verdict. No Lean formalization is claimed.
