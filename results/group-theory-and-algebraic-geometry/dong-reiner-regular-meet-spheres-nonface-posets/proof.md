# The homotopy type of non-face posets of regular meet spheres (2002)

## Historical question

Xun Dong, [*Alexander duality for projections of polytopes*](https://doi.org/10.1016/S0040-9383(01)00037-4), Topology 41 (2002), 1109–1121, §1.1 Question 1, §3 Definition 23, Proposition 24, Lemmas 25–26, Theorem 27, Remark 28. Dong attributes the question to Reiner; the [April 1998 author manuscript](https://www-users.cse.umn.edu/~reiner/Papers/Spanier.tex) discusses homotopy types of non-face posets and a broader regular-cell setting. Dong's exact meet-restricted question asks whether the non-face poset of a regular cell decomposition of a sphere with n vertices has the expected spherical homotopy type. We write D for the actual sphere dimension: the convention in Dong's Lemma 26, Theorem 27 and Remark 28 is D=d−1, giving target dimension n−D−3. We address that intended statement, not a dimension typo. The [official indexed journal text](https://www.sciencedirect.com/science/article/pii/S0040938301000374) contains the relevant statements, but the publisher PDF was inaccessible for visual comparison. Dong already proves the polyhedral and PL cases. No assertion concerning the unrestricted non-meet case.

## Theorem

Let K be a finite regular CW decomposition of the topological D-sphere, with vertex set V of cardinality n, and with the meet property (intersection of two closed cells is a closed cell or empty). Its non-face poset N(K) consists of all nonempty proper subsets of V that are not the vertex set of a closed cell. Then |Δ(N(K))| ≃ S^{n−D−3}, interpreting S^(−1) as the empty realization.

The proof also works when the barycentric subdivision is a closed integral homology manifold with the homology of a sphere. This larger class is used during the construction; intermediate spaces need not remain topological spheres.

## Proof

Use closed cells, order them by inclusion into P(K), and adjoin an empty face 0 of dimension −1 when needed. The meet property implies existence of a join σ∨τ whenever a common actual closed-cell upper bound exists: intersect all common bounds. There is no formal greatest element.

Let T(K) be the simplicial complex on V formed by filling every cell's vertex set with a simplex. Its cover by maximal vertex simplices has the same nerve as the maximal closed-cell cover of K: intersections are simplices or closed cells, respectively. Hence T(K) ≃ K by the nerve lemma. In particular V is not a face of T(K). For a simplicial complex T on V define T^∨ = {E⊆V : V\E∉T}.

Dong's Proposition 24 identifies the cell poset with its image under the vertex-set map. His Lemma 25 gives |Δ(N(K))| ≃ |T(K)^∨|. For completeness, let Q ⊂ N(K) be the poset of proper subsets outside T(K). If x∈Q, its upper fiber in Q has minimum x. Otherwise let μ be the least closed cell containing x and choose w∈V(μ)\x. For z∈Q with z⊇x, deleting w keeps z outside T(K), since any cell containing z\{w} contains x, so contains μ and w and would contain z. The deletion is pointwise below the identity and its image has maximum V\{w}, itself outside T(K) for the same reason. Quillen's upper-fiber lemma applies, and complementation identifies Q with the opposite of the nonempty face poset of T(K)^∨. This also handles empty posets.

For any nonempty cell σ in a regular CW integral homology D-manifold, Δ(P(K)_{>σ}) is an integral homology sphere and a homology manifold of dimension D−dim σ−1: take the link of a complete flag ending at σ in the barycentric subdivision; links of links are again links. For σ=0 use P(K) itself. The proper lower intervals and strict intermediate intervals have the appropriate sphere homology by applying the same flag-in-boundary argument to the regular boundary of the larger cell.

We also use generalized Poincaré–Alexander–Lefschetz duality: in a closed integral homology r-manifold Y with the homology of S^r, the complement of a proper nonempty contractible subcomplex U is acyclic. For r>0 orientability follows from the integral top homology; H_i(Y\U;Z) ≅ H^{r−i}(Y,U;Z) and the cohomology exact sequence computes the groups. For r=0 this is the two-point case. The integral homology-manifold form follows from the dual-block filtration, whose relative groups are concentrated in complementary dimensions by the link homology condition.

### The cellular cone operation

Fix a vertex v. Let A be the subcomplex of closed cells avoiding v, and B⊆A the subcomplex of faces admitting a common actual closed-cell upper bound with v. Include 0 in B. Form
\[
 K_v=A\cup_B(v*B).
\]
Its cone cells are v and v*σ for σ∈B nonempty. This is a genuine regular CW complex: each closed cone cell is a closed ball, and intersections of cone cells are cones on the base intersections; intersections of old cells with cone cells occur in the bases. Hence the meet property persists, and the vertex labels remain V. No assertion is made that this is a geometric subdivision or homeomorphism.

**Old cells and global homotopy.** The face-poset map f:P(K_v)→P(K) is the identity on A and sends v*σ to v∨σ. For a lower fiber over μ avoiding v, the maximum is μ. Over μ containing v, the fiber consists of retained faces below μ and their cones; the ascending monotone map sending each old face to its cone and fixing the cone cells retracts onto a poset with minimum v. Hence all lower fibers are contractible, so K_v≃K. For a fixed retained α, the same proof applies to f restricted to strict upper intervals of α. When μ>α contains v, the ascending map has image with minimum v*α; otherwise the maximum is μ. Thus all old-cell upper intervals retain sphere homology.

**New-cell upper intervals.** Fix σ∈B, including 0. Put C=P(K)_{>σ}, λ=σ∨v, r=D−dim σ−1≥0. The order complex Δ(C) is a closed integral homology r-manifold with sphere homology. A cell of C contains v iff it is ≥λ. Define
\[
 U=\{\tau\in C:\tau\ge\lambda\},\quad L=C\setminus U,\quad
 M=\{\tau\in C:\tau,\lambda\text{ admit a common actual upper bound}\}.
\]
The filter U has minimum λ; its order complex is contractible and proper. Its geometric complement deformation retracts onto Δ(L) by deleting U barycentric coordinates and renormalizing. Hence Δ(L) is acyclic by duality. The join map τ↦τ∨λ on M is monotone and above both the identity and the constant at λ, so Δ(M) is contractible.

These two order complexes cover Δ(C). A chain either avoids U or includes an element above λ, in which case its maximum bounds every member and λ. The intersection is Δ(L∩M), with reduced homology shifted down by one from Δ(C) by Mayer–Vietoris, i.e. that of S^{r−1}. In the case r=0 the two covering complexes are disjoint points and the intersection is empty. For r≥1 the intersection is nonempty by connectedness. A cell τ>σ lies in L∩M precisely if it avoids v and admits a common bound with v: such a bound also bounds λ=σ∨v. This is just the set of τ∈B strictly above σ. Its cone-cell correspondence identifies it with the strict upper interval of v*σ in K_v. Thus the new upper link has homology S^{D−dim(v*σ)−1}.

**Purity and every link.** A maximal base σ has empty strict upper interval in B. By the preceding sphere-homology computation this is possible only when dim σ=D−1. Thus the cone is pure D-dimensional (for D=0 interpret B as {0}). Every retained face outside B lies in a retained maximal D-cell, since no old cell containing it contains v; every face in B lies in a full-dimensional cone. Purity follows. The link of a barycentric simplex given by a chain of cells is the join of the proper lower interval of its first element, all strict intermediate intervals, and the strict upper interval of its final element. The lower and intermediate intervals have sphere homology by regularity, and the final interval by the calculations just made. The reduced Künneth formula for joins gives the expected sphere homology of every simplex link, proving the closed integral homology-manifold condition. Global sphere homology follows from K_v≃K.

### Elementary collapses and finite iteration

Every cone cell has its vertex set contained in an old common bound, so T(K_v)⊆T(K). For E⊆V\{v},
\[
 E\in T(K)\setminus T(K_v)\ \Longleftrightarrow\
 E\cup\{v\}\in T(K)\setminus T(K_v).
\]
The forward implication follows because any old cell containing E must contain v; otherwise E would survive in A. Conversely, if E survives but E∪{v} does not, E cannot be in a cone cell, and hence lies in a retained old cell ξ. Select an old cell μ containing E∪{v}. The meet ξ∩μ contains E, avoids v and is in B because μ is a common bound; its cone contains E∪{v}, contradiction. Remove the difference pairs (E,E∪{v}) in descending |E|. At each step all larger difference cofaces have been removed, while a coface in the target would imply E was in the target. Thus E is free with unique proper remaining coface, giving elementary collapses T(K)↘T(K_v). This extends Dong's pairing.

Pull each vertex once. After a vertex w is pulled, it is an apex in the face structure of every incident cell. That property persists under another pull z: a new cone z*η containing w has base η a cone on a face ρ with apex w, and the two cone factors interchange in the face poset, making w the apex over z*ρ. After all vertices have been pulled, induction on cell dimension using any apex and its base shows that every cell has simplicial face structure. By the meet property and vertex-set identification the resulting complex is an abstract simplicial complex S on V. It has dimension D, the homology of S^D, and is a closed integral homology manifold. Concatenating the collapses gives T(K)↘S. Under combinatorial Alexander duality an elementary collapse of (E,F) reverses to a collapse of the complementary pair (V\F,V\E) in the dual complexes (Dong Lemma 10). Therefore S^∨↘T(K)^∨.

### The simplicial end

If D=0, S is two isolated vertices and the dual has empty realization. Otherwise every ridge is in exactly two facets. The facet-adjacency graph is connected, because each adjacency component supplies an independent top cycle over F_2 and top homology has dimension one. Thus S is a simplicial pseudomanifold without boundary, with n≥D+2.

For n≥D+5, every subset of at most three vertices belongs to S^∨, since its complement has at least D+2 vertices. Consequently S^∨ contains the full two-skeleton of the simplex and is simply connected. Simplicial Alexander duality yields the homology of S^{n−D−3}. This sphere has dimension at least two; Hurewicz gives a map from it inducing a homology isomorphism, and homological Whitehead makes that map a homotopy equivalence.

For D+2≤n≤D+4, the small-vertex pseudomanifold classification of Bagchi–Datta ([Discrete Mathematics 188 (1998), 41–60](https://doi.org/10.1016/S0012-365X(97)00273-2)) says the realization is a sphere or an iterated suspension of the real projective plane. The latter is excluded by integral homology. The exact conclusion is in the publisher abstract; corroborating sources are Datta's [arXiv:math/0701735v1](https://arxiv.org/pdf/math/0701735v1#page=24), Theorem 5.25 for D+3, and Basak–Saha's [arXiv:2612.23460v1](https://arxiv.org/pdf/2612.23460v1#page=9), Proposition 3.12 for D+4; normality there follows from connectedness of links of codimension at least two in S. The D+2 case is the simplex boundary. Thus S is a simplicial topological sphere here, and Dong's Lemma 26 directly gives S^∨≃S^{n−D−3}. Combining the two ranges and the collapses, |Δ(N(K))|≃|T(K)^∨|≃|S^∨|≃S^{n−D−3}. ∎

## Related work and attribution

Dong's already-established dual reduction, dual-collapse reversal, simplicial sphere case, and geometric pulling pairing are explicitly credited. Santos–Sturmfels [arXiv:math/0202104v2](https://arxiv.org/pdf/math/0202104v2#page=11) Theorem 10 extends to oriented-matroid subdivisions with pulling, Minian–Rodríguez [arXiv:1206.3368v1](https://arxiv.org/pdf/1206.3368v1) treats dual homotopy and reduced lattices, and Capitelli–Minian [arXiv:1403.1291v1](https://arxiv.org/pdf/1403.1291v1) treats nonhomogeneous simplicial manifolds. Classical tools include Björner's [Topological Methods](https://publish.illinois.edu/ymb/files/2020/03/Bjorner_TopMeth.pdf#page=30), Theorem 10.5, and Bredon's [Topology and Geometry](https://doi.org/10.1007/978-1-4757-6848-0), Chapter VI, §§6–8. The new mechanism is the preservation of all homology-manifold link conditions under non-geometric conical pulling. No absolute priority claim is made.

## AI Usage

An OpenAI research agent derived the proof and investigated the source and related literature.

## AI Reviewers

An independent OpenAI Dot agent checked the complete mathematical proof, intended question scope, exact source limitations, and relevant prior work, including the small-vertex theorem. No Lean formalization is claimed.
