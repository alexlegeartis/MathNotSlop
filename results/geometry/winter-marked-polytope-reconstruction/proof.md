# Finite marked polytope reconstruction and ridge rigidity (2023)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 1 January 2027.

**Abstract.** We give an alternative proof of the finiteness of marked convex polytope realizations with specified edge graph, edge lengths and vertex-mark distances, and a Lean formalization of the bisector argument also used by Blake Stone for uniqueness when the face lattice is known and the mark lies in the relative interior of a face of codimension at most two. These are Questions 5.12 and 5.13 of Martin Winter (2023), both answered in Stone's manuscripts of 24 December 2026. Finiteness also follows from Connelly's earlier suspension rigidity theorem. Our alternative uses the cycle form of Sabitov's volume theorem. The formalization uses explicit established geometric and algebraic inputs.

Martin Winter [1, §5.8, Questions 5.12 and 5.13, arXiv v1 pp. 25–26] poses two reconstruction problems for labelled convex polytopes. Write the distances from the vertices to a specified marked point as the radii.

> Given the edge graph, edge lengths and radii, are there only finitely many convex polytopes up to marked congruence? If in addition the face lattice is given, is the marked polytope unique when the mark is in the relative interior of a face of codimension 0, 1 or 2?
>
> Winter (2023), [1, Questions 5.12 and 5.13] (paraphrased; arXiv v1 pp. 25–26).

Winter's earlier uniqueness theorem covered interior and facet marks, and ridge marks provided the competing dihedral angles agree. His Example 4.12 shows why even with the whole face lattice the codimension-three case is different. Blake Stone answered both questions in manuscripts first committed on 24 December 2026 (21:07 UTC for finiteness [11] and 21:13 UTC for ridge uniqueness [12]), before the first publication of this note on 26 December. His finiteness proof and the first version of this note use the signed angular closure and separation of square-root singularities; the proof below instead combines a closed suspension's volume with integrality. The negative-bisector augmentation and its order comparison for ridge uniqueness are common to Stone's paper and the original note. We do not claim firstness for either question.

Translate the marked point to the origin. For a finite labelled vertex set \(I\) let \(p_i\) be the vertex vectors. A marked congruence respects every label as well as the mark. Distinct ambient dimensions are harmless: the isometry is between the joint affine spans of the vertices and mark. Equivalently, two configurations have the same Gram matrix \(G=(\langle p_i,p_j\rangle)_{i,j\in I}\). Indeed
\[
  2G_{ij}=|p_i|^2+|p_j|^2-|p_i-p_j|^2.
\]
Equality of Gram matrices makes the correspondence \(\sum_i c_i p_i\mapsto\sum_i c_i q_i\) well-defined and isometric, since the squared norms of all linear combinations agree, and the same argument gives the inverse. The argument also allows a vertex coinciding with the mark. All codimensions are intrinsic affine codimensions. A point of a finite nonempty convex hull belongs to its relative interior exactly when it can be represented by a convex combination with strictly positive weights at every listed vertex. For the forward implication, a relative interior point \(z\) can be written as \(z=\varepsilon v+(1-\varepsilon)w\), with \(w\) in the hull and \(\varepsilon>0\) small, for each vertex \(v\); averaging these representations gives the positive coefficients. For the converse, a proper supporting face cannot contain a convex combination with positive weights at every vertex, because all vertices outside the face have strict supporting slack.

## Finiteness of marked polygons

**Lemma 1 (finite radical heights).** Fix real polynomials \(f_1,\ldots,f_m\). The set \(T\) of real numbers \(t\) admitting real \(y_1,\ldots,y_m\) with
\[
 y_i^2=f_i(t),\qquad t(y_1+\cdots+y_m)^2=1
\]
is finite.

*Proof.* For each \(t\in T\), choose such \(y_i(t)\). In the ring of real-valued functions on \(T\), use the map \(\mathbb R[X]\to\mathbb R^T\) evaluating polynomials at \(t\). Each \(y_i\) satisfies the monic equation \(Z^2-f_i(X)=0\), so is integral over \(\mathbb R[X]\). The integral elements constitute a subring (the standard integral-element theorem). Thus \(z=(\sum_i y_i)^2\) is integral. Write one monic annihilating polynomial as
\[
 Q(X,Z)=\sum_{j=0}^N a_j(X)Z^j,\quad a_N=1.
\]
For \(t\in T\), \(t z(t)=1\). Multiplying \(Q(t,z(t))=0\) by \(t^N\) yields
\[
 P(t)=0,\qquad P(X)=\sum_{j=0}^N a_j(X)X^{N-j}.
\]
But \(P(0)=1\), so \(P\) is a nonzero polynomial. Every element of \(T\) is one of its finitely many roots. \(\square\)

**Lemma 2.** Fix the consecutive squared edge lengths \(L_i\) and squared marked-point distances \(A_i\) of a convex \(m\)-gon in cyclic labelled order. There are finitely many marked convex polygon shapes, including when the mark is outside its plane or outside the polygon.

*Proof.* Choose an orthonormal chart in the affine plane of the polygon [9, Theorem 6.49 and Definition 6.55], with its origin the orthogonal projection of the marked point, and write its vertices as \(x_i\in\mathbb R^2\) in counterclockwise order, with subscripts modulo \(m\). Let \(h\) be the perpendicular distance from the mark to the plane and \(t=h^2\). The data impose
\[
 |x_i|^2=A_i-t,\qquad |x_{i+1}-x_i|^2=L_i.
\]
Put \(D_i=\det(x_i,x_{i+1})\) and \(D=\sum_i D_i\). Convexity and the chosen orientation give \(D>0\). For completeness, if \(x_j\) is any vertex then each \(\det(x_{i+1}-x_i,x_j-x_i)\) is nonnegative, and is positive when \(x_j\) is not an endpoint of that edge. Their sum telescopes to \(D\), so \(D>0\) even if the projected mark is outside the polygon.

Polarizing the squared edge equation gives \(x_i\cdot x_{i+1}=(A_i+A_{i+1}-2t-L_i)/2\). The two-dimensional Gram determinant identity now gives
\[
 D_i^2=(A_i-t)(A_{i+1}-t)
 -\left(\frac{A_i+A_{i+1}-2t-L_i}{2}\right)^2
 = L_i(A_i-t)-\left(\frac{A_i-A_{i+1}+L_i}{2}\right)^2.
 \tag{1}
\]
To obtain a constraint involving all the \(D_i\), reflect the marked point across the plane and join both points to the boundary cycle. In \(\mathbb R^3\) use the labelled vertices \((x_i,0)\), \(a_+=(0,0,h)\), \(a_-=(0,0,-h)\). Consider the oriented simplicial 2-cycle consisting of the triangles \((a_+,x_i,x_{i+1})\) and \((a_-,x_{i+1},x_i)\). Each spoke occurs with opposite boundary orientations in successive triangles and each equatorial edge occurs once in each fan with opposite orientations, so the boundary is zero. Its fixed squared edge lengths are precisely the \(L_i,A_i\). We do not require this suspension to be convex, and when \(h=0\) the two distinct pole labels coincide geometrically. The generalized oriented volume of an arbitrary such closed triangle cycle with fixed lengths has finitely many possible values, by the cycle form of Sabitov's theorem [2, Theorem 1.7]. This includes degenerate configurations and self-intersections, and its volume is the sum of the signed tetrahedral determinants divided by 6. Here the two determinants for edge \(i\) are both \(hD_i\); hence the volume is \(hD/3\). It follows that \(v=hD\) belongs to a finite set.

The height \(t=0\) is already a single possibility. When \(t>0\), \(h>0\) and \(D>0\) imply \(v\ne0\). For each fixed nonzero possible \(v\), normalize by setting \(y_i=D_i/v\). Equation (1) expresses \(y_i^2\) as a fixed polynomial in \(t\), and
\[
 t\left(\sum_i y_i\right)^2=h^2(D/v)^2=1.
\]
Lemma 1 says that this \(v\) allows finitely many heights. The finite set of volumes therefore gives finitely many heights in total.

At any fixed height, equation (1) allows at most two values for each signed determinant \(D_i\), including the possible zero determinant without exception. These determinants and the squared lengths and radii suffice to recover the polygon up to rotation. Start from any nonzero vertex. Given \(x_i\ne0\), a specified scalar product with \(x_i\) and specified determinant with \(x_i\) determine \(x_{i+1}\) uniquely: they give its coordinates in the basis \(x_i,Jx_i\), where \(J\) denotes the counterclockwise right-angle rotation. The scalar product is already determined by the length data and \(t\). If a vertex is zero, it is the only one, since the vertices are distinct, and the cyclic ordering may start immediately after it, leaving the zero vertex last. Every determination step thus has a nonzero preceding vertex. Matching the first nonzero vertex by a rotation shows that equal height-and-determinant codes have identical pairwise distances. The perpendicular distance \(\sqrt t\) then recovers the marked spatial configuration up to marked congruence. Finiteness of the possible codes proves the lemma. \(\square\)

**Theorem 1 (Winter's Question 5.12).** For prescribed edge graph, edge lengths and vertex-mark distances there are finitely many labelled convex realizations up to marked congruence, without assuming the face lattice.

*Proof.* A face lattice is a family of subsets of a finite label set, so there are finitely many possible face lattices. Each fixes the intrinsic dimension and the two-dimensional face sets. A two-face is a convex polygon: orthonormal plane coordinates, cyclic boundary order and strict support of each edge at the remaining vertices follow from the usual polytope face description [3, Theorems 3.5–3.6 and 3.8; 4, face-lattice theorem]. Lemma 2 gives finitely many distance matrices on that face; if its cyclic order is not fixed, allow all the finitely many cyclic labelings. Fixing choices for every two-face gives only finitely many data collections for each face lattice. Winter's version of the Cauchy–Alexandrov boundary rigidity theorem [1, Theorem B.1, arXiv v1 p. 26] says that congruent corresponding two-faces under a face-lattice isomorphism determine the whole convex polytope up to the corresponding isometry. Apply it in the common intrinsic dimension after choosing coordinates in each affine hull. The point and segment cases have their unmarked pairwise distances determined by the graph and lengths alone; the polygon case is the lemma. Thus for every set of prescribed data only finitely many full squared vertex-distance matrices occur. The fixed squared mark distances turn each one into exactly one Gram matrix by the polarization formula above. This proves marked finiteness without imposing any location of the mark or common ambient dimension. \(\square\)

## Rigidity when the mark lies on a ridge

Winter's interior comparison theorem [1, Theorem 4.7, arXiv v1 p. 17] states that for combinatorially equivalent polytopes, if \(Q\) has an interior origin, its edges are no longer than the corresponding edges of \(P\), and its vertex-origin distances are no smaller, then the labelled marked polytopes are congruent. The facet case of [1, Theorem 4.11, arXiv v1 p. 18] gives the same conclusion for \(Q\) whose origin is in the relative interior of a facet, because the two corresponding tangent cones are halfspaces in their intrinsic Euclidean spaces. The same applies to corresponding faces of any dimension after restriction to the affine hulls. In that restriction, project \(P\)'s marked point to its face's affine hull if necessary. This only decreases its vertex-origin radii and so preserves the required comparison. Equality of the resulting radii implies the projection had zero perpendicular distance. The rank-zero case is immediate; the one-dimensional interior and facet cases follow from the segment length and the triangle inequality. These are precisely the two comparison principles used below.

**Theorem 2 (Winter's Question 5.13).** Let \(P,Q\) be labelled convex polytopes with the same face lattice, equal corresponding edge lengths and equal corresponding vertex-mark distances. If the mark of \(Q\) is in the relative interior of a nonempty face of intrinsic codimension at most two, then the polytopes are marked congruent. No location restriction on the mark of \(P\) is required.

*Proof.* Codimensions zero and one are the interior and facet comparison principles just described. Suppose the marked origin of \(Q\) is in the relative interior of a ridge \(F_Q\); let \(F_P\) be its corresponding ridge. The interior comparison applied intrinsically to the ridge itself yields equality of the marked Gram matrices there. This includes a zero-dimensional ridge: its only vertex has radius zero in both polytopes. Write the origin of \(Q\) as a convex combination of all vertices of \(F_Q\) with strictly positive coefficients. Equality of Gram matrices implies that the same combination in \(P\) has squared norm zero. Therefore the mark of \(P\) is also in the relative interior of its ridge.

Every ridge \(F_X\), for \(X=P,Q\), belongs to precisely two facets \(H_{0,X},H_{1,X}\) whose intersection is \(F_X\) [8, arXiv v2 p. 39]. Pair the facets according to the given labels. In each of the two, the ridge is a facet with the mark in its relative interior. Apply the facet comparison to each corresponding pair. It follows that all Gram entries of each corresponding pair of incident facets agree.

Let \(W_X\) be the linear span of the ridge of \(X\). These affine hulls are linear, since zero belongs to the ridge. Orthogonal projection onto \(W_X\) [9, Theorem 6.49] supplies for each incident facet a unit vector \(u_{b,X}\), perpendicular to \(W_X\), directed from the ridge toward that facet. Indeed the facet span is \(W_X\) plus the span of any one additional vertex; its nonzero perpendicular component can be normalized. All its other vertices have perpendicular components of the same sign: use a functional supporting the ridge in that facet, zero on \(W_X\) and strictly negative on each nonridge vertex. Thus every vertex \(v\) of \(H_{b,X}\) has a decomposition
\[
        v=w+\lambda u_{b,X},\qquad w\in W_X,\quad \lambda\ge0,
\]
with \(\lambda>0\) away from the ridge. Since both facets are distinct hyperplanes in the intrinsic affine span, their sum spans that whole space, and the two rays are independent modulo \(W_X\). In particular \(r_X=|u_{0,X}+u_{1,X}|>0\). The corresponding values of \(\lambda\) agree in \(P,Q\), since \(\lambda\) is the distance from the vertex to the ridge span; equality of facet Gram matrices implies that distances to every linear combination of ridge vertices agree, hence also the minimum such distance.

We now choose a small exterior apex for each polytope. Their direction is the negative of the normalized sum of the two facet rays:
\[
      e_X=\frac{u_{0,X}+u_{1,X}}{r_X},\qquad
      a_X=-s e_X,\qquad X'=\operatorname{conv}(X\cup\{a_X\}).
\]
Here \(s>0\) is the same for both polytopes. A supporting functional of \(H_{0,X}\) at value zero vanishes on \(W_X\) and \(u_{0,X}\), and is strictly negative on \(u_{1,X}\); the latter follows by evaluating it at a vertex of \(H_{1,X}\) outside the ridge. Hence it is strictly positive on \(a_X\). The other incident facet is treated identically. Every remaining facet already has strictly positive slack at the origin: a supporting functional with equality at zero must vanish on the entire ridge by its strictly positive convex-combination representation. Finiteness of the set of facets therefore allows \(s>0\) small enough that \(a_X\) is strictly beneath all remaining facet hyperplanes. The apex lies in the intrinsic affine span, so dimension is unchanged.

By the strict beneath-beyond face theorem [3, Theorem 3.15, p. 137], the new convex hull has the unchanged nonvisible facets and the cones over the horizon ridges, where each horizon ridge is incident to one visible and one nonvisible facet. More generally, an unchanged proper face is an old face contained in a nonvisible facet; an apex-containing proper face is the cone over an old face contained in both a visible and a nonvisible facet. Include the empty face and whole polytope in this description. The visibility pattern is exactly the same in both given face lattices and no facet contains either apex in its supporting plane. Their augmented face lattices thus agree. Every old vertex surviving in the augmentation lies in a nonvisible facet. Conversely every vertex that lies in a nonvisible facet is still a vertex, since that facet is unchanged. For the omitted vertices, all incident facets are visible and contain the ridge. Since the intersection of all facets containing a vertex is that vertex [4, author manuscript Theorem 15.1.2], the only possibly omitted vertex is the ridge when the ridge is a singleton. This vertex itself is zero in both realizations. This argument handles intrinsic dimension two without requiring that all old vertices survive. The augmentation of a polytope with a nonempty ridge has dimension at least two, so it has at least three vertices; an edge with two old labels must then come from an old face of size two. An apex edge must join the apex to a vertex in a visible facet by the horizon description. These conclusions identify all required edge correspondences, including the case in which the ridge vertex disappears.

The origin lies in the relative interior of \(X'\). To see this, suppose a linear functional \(\ell\) is nonpositive on all its vertices. The old omitted vertices, if any, are zero, so it is nonpositive on every old vertex as well. Positive convex weights on the ridge imply \(\ell|_{W_X}=0\); evaluation at the vertices in the two incident facets now shows \(\ell(u_{0,X}),\ell(u_{1,X})\le0\). Nonpositivity at \(a_X\) implies \(\ell(u_{0,X})+\ell(u_{1,X})\ge0\), so both values are zero. Since \(W_X\) and the two rays span the intrinsic space, the functional vanishes on all the augmented vertices. Stiemke's alternative [5; 13, Theorem 4.7, p. 47] now gives a vector of strictly positive weights with weighted sum zero, which can be divided by the positive sum of its entries. Equivalently, the origin is in the relative interior. No claim about interior in a larger ambient space is needed.

For the comparison theorem the new edge length is what matters. The bisector is unit and perpendicular to the ridge; for either facet ray one has
\[
 \langle u_{b,X},e_X\rangle
 =\frac{1+\langle u_{0,X},u_{1,X}\rangle}{r_X}=\frac{r_X}{2}.
\]
For \(v=w+\lambda u_{b,X}\), with \(\lambda\ge0\), this gives the exact identity
\[
             |v-a_X|^2=|v|^2+s^2+s\lambda r_X. \tag{2}
\]
Swap \(P,Q\) if needed so that \(r_Q\le r_P\). This is legitimate because the mark-in-ridge property has already been proved for both. In (2), the corresponding \(|v|\), \(\lambda\), and \(s\) agree. Thus every apex edge of \(Q'\) is no longer than its counterpart in \(P'\); old edges agree in length. All the labelled radii agree, as the apex radius is \(s\).

The two augmented polytopes are now exactly in the situation of Winter's interior comparison. It gives equality of their complete marked Gram matrices. Restriction to the retained old vertices gives all their original Gram entries. Each removed vertex equals zero in both, so its Gram entries agree as well. Consequently \(P,Q\) have identical marked Gram matrices. The initial isometry argument proves the theorem. \(\square\)

## Earlier work and scope

The finiteness phenomenon of Theorem 1 was already implicit in the much earlier work on suspension rigidity. Connelly's theorem [6, Theorem 2, and its corollary] precludes a nonzero-volume suspension flex with varying distance between poles and in particular rules out flexing embedded suspensions. Homma and Maehara [7, Theorem C, p. 566] explicitly recorded the planar-equator special case of Connelly: the symmetric-pole suspension in a flex has zero equatorial area (and winding). To see the implication for this question, use the suspension in Lemma 2 with positive \(h\). Both fans are embedded even if the orthogonal projection of the marked point is exterior to the polygon: cross-sections parallel to the equator are homothetic copies of its convex polygon, and the open fans lie on opposite sides. The two fans glued along the equator form an embedded triangulated sphere, with nonzero signed volume and pole distance \(2h\). If infinitely many positive heights occurred then the semialgebraic set of coordinate tuples satisfying the squared lengths and strict counterclockwise support inequalities would have a connected semialgebraic component with nonconstant height. In such a component there is a continuous semialgebraic path with varying height (the standard semialgebraic cell decomposition and path-connected components theorem [10, §§2.4–2.5]). This would give a forbidden suspension flex. The perpendicular height zero contributes just one value, and at fixed height the finite cyclic determination argument applies. The face-lattice and Cauchy–Alexandrov reduction in Theorem 1 then gives the full earlier implication, not just local rigidity. We accordingly present Theorem 1 as an alternative derivation of an earlier consequence, not a first solution of Question 5.12. The algebraic proof above avoids invoking a flex or semialgebraic path.

Stone [12] proves the case of unrestricted corresponding ridge angles by precisely the same comparison of bisector augmentations. His treatment handles a two-dimensional marked polygon separately by a triangular fan; the present proof includes this case by allowing the marked singleton ridge to disappear and restoring its zero Gram entries. Neither argument establishes the full one-sided comparison at an unknown ridge angle. The comparison in (2) uses the ability to order the two unknown values \(r_X\) and thus apply Winter's monotone interior theorem to different exterior apices. Neither result asserts uniqueness without the face lattice, or treats general graph embeddings rather than convex polytopes. The codimension-three counterexample from Winter remains intact. In his later paper, Fabien Stepho [14, p. 6] notes finiteness for interior marks using Winter's Theorem 4.7 and the finite choice of face lattices; that observation has the narrower interior scope. His examples refute different graph-only reconstruction assertions, and his accompanying Lean proof does not cover the arbitrary-mark finiteness remark or ridge uniqueness.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/7d3d0a75222ba41de1dc64033140cfb5d8aa83c0/results/geometry/winter-marked-polytope-reconstruction/lean) checks both theorems for actual labelled convex polytopes, allowing arbitrary ambient dimensions, with the Gram matrix encoding exactly the marked congruence class. In particular it verifies the two-face chart and finite-height argument, the equality conditions, the actual ridge frame, the augmentation and edge correspondence, the strict interior test, and the final marked isometry including the possibly omitted zero vertex.

Four established results enter the alternative finiteness proof as explicit proposition inputs: the cycle form of Sabitov's theorem [2, Theorem 1.7], orthonormal affine plane coordinates [9, §6C], the convex polygon cyclic supporting-edge description [3, §3.3], and Cauchy–Alexandrov two-face rigidity [1, Theorem B.1]. The latter applies to each fixed face lattice in its intrinsic dimension. The determinant identity, closure and oriented volume calculation for the suspension, algebraic integrality argument, finite cyclic code and global finite enumeration are proved.

The ridge proof uses nine explicit prior results: Winter's interior and facet comparison principles [1, Theorems 4.7 and 4.11], the two-facet description of a ridge [8, arXiv v2 p. 39], orthogonal projection onto a finite span [9, §6C], the facet and paired-facet span dimension identities and the intersection of vertex facets [4, face-lattice theorem], Stiemke's theorem [5; 13, Theorem 4.7], and the strict beneath-beyond face classification [3, Theorem 3.15]. There are two separate span inputs: completing the ridge span by one nonridge vertex in each containing facet, and the two distinct facet hyperplanes spanning the ambient intrinsic space. All are applied to the actual facets and augmented hulls, not supplied as assumptions about the desired rigidity. In particular the augmentation input is a single-polytope face theorem; the paired comparison, shared face lattice, edge inequalities and equality of Gram matrices are proved internally.

The classical orthogonal decomposition is already formalized in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L201). A separate [Lean proof in Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/df9c7ac500af0f1a6f7eb390f99b13f6509b6a12/proofs/arxiv-2302.14194.lean) treats Winter's earlier Theorem 2.1 for full-dimensional simplices with an interior mark, not either question here. Neither is used to discharge the whole named geometric inputs in this development. Stone's two manuscripts contain proofs on paper and do not claim Lean verification. Our formalization of the bisector argument also used by Stone remains conditional on the nine established inputs just specified. The historical implication from Connelly's theorem is explained separately in prose, not formalized.

## AI Usage

OpenAI Dot developed the original arguments, the alternative finiteness proof and the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

A separate OpenAI Dot review checked the matched mathematical proof, the thirteen established inputs and independently replayed all nineteen Lean modules. This is AI review, not human peer review.

## Revision history

This revision replaces the angular-closure proof with a cycle-volume and integrality argument, simplifies the bisector comparison and handles the planar case within the same augmentation proof. It also adds the formal verification and credits the earlier proofs by Stone and the earlier implication from Connelly. Both mathematical conclusions are unchanged, but neither question is claimed as a first solution. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/winter-marked-polytope-reconstruction/note.pdf).

## References

[1] Martin Winter. Rigidity, tensegrity, and reconstruction of polytopes under metric constraints. *International Mathematics Research Notices*, 2024(9):7721–7747, 2024. [DOI](https://doi.org/10.1093/imrn/rnad298) · [arXiv:2302.14194v1](https://arxiv.org/abs/2302.14194v1).

[2] Alexander A. Gaifullin. Generalization of Sabitov's theorem to polyhedra of arbitrary dimensions. *Discrete & Computational Geometry*, 52:195–220, 2014. [DOI](https://doi.org/10.1007/s00454-014-9609-2) · [arXiv:1210.5408v1](https://arxiv.org/abs/1210.5408v1).

[3] F. P. Preparata and M. I. Shamos. *Computational Geometry: An Introduction*. Springer, 1985. [DOI](https://doi.org/10.1007/978-1-4612-1098-6).

[4] M. Henk, J. Richter-Gebert and G. M. Ziegler. [Basic properties of convex polytopes](https://page.math.tu-berlin.de/~henk/preprints/henk%20richter-gebert%20ziegler%26basic%20properties%20of%20convex%20polytopes.pdf). In J. E. Goodman and J. O'Rourke, editors, *Handbook of Discrete and Computational Geometry*, second edition, pp. 355–382, Chapman & Hall/CRC, 2004.

[5] E. Stiemke. Über positive Lösungen homogener linearer Gleichungen. *Mathematische Annalen*, 76:340–342, 1915. [DOI](https://doi.org/10.1007/BF01458147).

[6] R. Connelly. The rigidity of suspensions. *Journal of Differential Geometry*, 13:399–408, 1978. [DOI](https://doi.org/10.4310/jdg/1214434607).

[7] M. Homma and H. Maehara. Algebraic distance graphs and rigidity. *Transactions of the American Mathematical Society*, 319(2):561–572, 1990. [DOI](https://doi.org/10.1090/S0002-9947-1990-1012518-X).

[8] G. M. Ziegler. Convex polytopes: extremal constructions and f-vector shapes. In E. Miller, V. Reiner and B. Sturmfels, editors, *Geometric Combinatorics*, IAS/Park City Mathematics Series 13, pp. 617–691, AMS, 2007. [arXiv:math/0411400v2](https://arxiv.org/abs/math/0411400v2).

[9] Sheldon Axler. *Linear Algebra Done Right*. Fourth edition, Springer, 2024. [DOI](https://doi.org/10.1007/978-3-031-41026-0).

[10] J. Bochnak, M. Coste and M.-F. Roy. *Real Algebraic Geometry*. Springer, 1998. [DOI](https://doi.org/10.1007/978-3-662-03718-8).

[11] Blake Stone. [Finite metric reconstruction of convex polytopes with an arbitrary reference point](https://github.com/blakestone-x/math/blob/47c53dff71e4eb713586a46759f47fc1f670208d/Geometry/Winter-Finite-Pointed-Polytope-Reconstruction-20261224/paper.tex). Preprint, 2026.

[12] Blake Stone. [Unique metric reconstruction with the origin on a ridge](https://github.com/blakestone-x/math/blob/2377064fc5d1bb4b9a38663d6d3db38868698af7/Geometry/Winter-Ridge-Origin-Unique-Polytope-Reconstruction-20261224/paper.tex). Preprint, 2026.

[13] M. Grötschel. [Lineare Optimierung](https://www.zib.de/userpage/groetschel/teaching/skriptADMII.pdf). Lecture notes, Technische Universität Berlin, 2004.

[14] Fabien Stepho. [A missing triangle in polytope reconstruction](https://hexagonmath.org/pdf/2612.12886v1). Preprint, 2026.
