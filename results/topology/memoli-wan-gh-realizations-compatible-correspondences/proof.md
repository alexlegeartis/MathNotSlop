# Exact Gromov–Hausdorff realizations without compatible optimal correspondences (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Three compact metric spaces can admit a common ambient space realizing all three pairwise Gromov–Hausdorff distances, yet admit no three-way relation whose two-coordinate projections are all optimal correspondences. We construct three six-point spaces with this property, resolving the remaining reverse implication in the relationship question of Mémoli and Wan (2021). The other implication already fails by a direct consequence of a 2016 example of Ivanov and Tuzhilin, which we explain. We also give a four-point example showing that the optimal universal simultaneous approximation factor in either formulation is exactly two.

## Original question

Let $\mathcal M$ denote the isometry classes of nonempty compact metric spaces. In §6, p. 46, of their 2021 preprint, Mémoli and Wan [MW21] formulated two conjectures about triples $X_1,X_2,X_3\in\mathcal M$. In the first (Conjecture 2), there should exist a compact metric space $Z$ and isometric embeddings $\phi_i:X_i\hookrightarrow Z$ with
$$
d_H^Z(\phi_i(X_i),\phi_j(X_j))=d_{GH}(X_i,X_j)
\qquad (i,j\in\{1,2,3\}).
$$
In the second (Conjecture 3), there should exist a relation $R\subset X_1\times X_2\times X_3$ for which each two-coordinate projection $e_{ij}(R)$ is an optimal correspondence. Immediately afterward they write:

> It seems also interesting to elucidate the relationship between these two conjectures:

and, following a discussion of the two-space realization theorem, suggest that Conjecture 3 could imply Conjecture 2. Both formulations and the relationship question occur in the first and revised May 2021 arXiv versions; the journal article appeared in 2023 [MW21].

We interpret the relationship question pointwise: for a given triple, does either of the two properties imply the other? Their universal assertions are different questions. Petrunin [P23, Exercise 5.13 and its semisolution] poses the negation of the universal common-ambient assertion and indicates a counterexample construction. The original suggested pointwise implication also fails by a direct consequence of an earlier example of Ivanov and Tuzhilin [IT16a, Example 3.6]. We prove the reverse nonimplication, with all spaces finite, and explain the earlier direction and a sharp quantitative relaxation.

Write $H(X_1,X_2,X_3)$ for the common-ambient property in Conjecture 2 and $C(X_1,X_2,X_3)$ for the compatible-correspondences property in Conjecture 3.

## Definitions and classical pairwise facts
For nonempty metric spaces $X,Y$, a correspondence $C\subseteq X\times Y$ has surjective coordinate projections. Its distortion is
$$
\operatorname{dis} C=\sup_{(x,y),(x',y')\in C}|d_X(x,x')-d_Y(y,y')|.
$$
For nonempty compact metric spaces $d_{GH}(X,Y)=\tfrac12\min_C\operatorname{dis}C$; the minimum is attained, and there is a compact common ambient metric space realizing the GH distance by the Hausdorff distance of the two isometric copies. These are standard [BBI01, Theorem 7.3.25], [IIT16, Theorem 2.6 and Corollary 2.7], and are used in [MW21, Theorem 2.11 and Lemma 2.12]. We use the conventional supremum definition of distortion (the displayed definition on p. 11 of the latter preprint has an evident misprint, writing inf rather than sup). Also, if copies of $X,Y$ lie isometrically in any common metric space $Z$ and $d_H^Z(X,Y)\le r$, then the pairs of distance at most $r$ form a correspondence of distortion at most $2r$. For compact sets, minima in the Hausdorff-nearest-point condition are attained, and the distortion bound is the triangle inequality. If a correspondence between two finite spaces has distortion strictly below the smaller of their minimum nonzero distances, then it is the graph of a bijection: two distinct points paired to the same point would give distortion at least that minimum, in either direction, and both projections are onto.

## Exact realization does not imply compatible optimal correspondences
**Theorem 1.** There is a triple of six-point metric spaces satisfying $H$ but not $C$, with all pairwise Gromov–Hausdorff distances equal to 5.

*Proof.* Use six labels $S=\{a,b,c_1,c_2,c_3,c_4\}$. Let $L=(120,144,168,192)$ and three vectors
$$
u_A=(5,6,6,0),\quad u_B=(5,-6,0,6),\quad u_C=(5,0,-6,-6).
$$
For space $i$ set $d_i(a,b)=15$, $d_i(c_k,c_l)=210$ for distinct anchors, and $d_i(a,c_k)=L_k+u_{i,k}$, $d_i(b,c_k)=L_k-u_{i,k}$. All anchor-to-endpoint distances are in [114,198], each of the two endpoint distances to a fixed anchor differs by at most 12<15. Thus triangle inequalities with $a,b,c_k$ hold. For a triangle with one endpoint and two anchors the sum of endpoint-to-anchor distances is at least $2\cdot114>210$, and their absolute difference is at most $198-114<210$. Anchor-only triangles are equilateral. These are genuine metrics.

The minimum nonzero distance is 15. Any correspondence of distortion at most 10 is a bijection; it must preserve $\{a,b\}$, the unique pair of points at base distance 15 (any other edge is at least 114). Once that pair is preserved, a moved anchor would mismatch base distances $L_k$ and $L_l$, whose difference is at least 24, hence the perturbed distance would differ by at least $24-12=12>10$. Only identity and $\tau=(a\,b)$ remain. Pairwise identity distortion is 12, whereas swap distortion is 10 (the first coordinate of each pair sum is 10, all others at most 6). So GH is 5 on each pair and each unique optimal correspondence is the swap. A compatible relation would force the label progression $x\mapsto\tau x\mapsto\tau^2x\mapsto\tau^3x=x$ around the three copies, which is impossible for $x=a,b$, since $\tau^3=\tau$. Surjectivity onto the first copy would require tuples with these labels. Thus $C$ fails.

Nevertheless there is an exact common ambient. Build a weighted finite undirected graph on the three disjoint copies; include, within each, every edge with its intrinsic metric length; between any two copies add matching edges of weight 5 specified by $\tau$ (anchors fixed, endpoints swapped). Take the shortest path metric $D$ on the connected graph. We prove each copy is isometric, i.e. no path with endpoints in the same copy is shorter than its original edge. Call all internal edges other than $ab$ long. Their lengths are at least 114, whereas the maximum intrinsic edge length is 210. A path containing at least two long edges costs at least 228, hence cannot shorten any intrinsic edge. It remains to examine zero or one long edge, using cross edges of length 5 and internal endpoint edges of length 15.
1. Between different anchors in the same copy, any path must use some long edge since the cross edges fix every anchor and no other short edges meet anchors. For exactly one long edge it must join those very anchors, so its length alone is 210.
2. Between the two endpoints $a,b$ in one copy, a zero-long-edge path uses either an internal endpoint edge (cost at least 15) or an odd number of cross edges, because each cross edge swaps the endpoint label. To return to the same copy with at least one cross edge requires at least two cross edges, hence in the odd case at least three, also cost$\ge15$. Any long edge costs more than 15.
3. Between an endpoint $x\in\{a,b\}$ and anchor $c_k$ in the same copy $i$, a one-long-edge path must travel from $x_i$ to some endpoint in copy $j$, traverse a single long edge to $c_{k,j}$, and return to $c_{k,i}$ via anchor-fixed cross edges. If $j=i$, any path changing $x$ to its opposite before that long edge incurs cost at least 15 by step 2; the possible intrinsic difference of endpoint-to-anchor distances is at most 12. If no endpoint change, the long edge itself is the requested original distance. If $j\ne i$, the path contains at least two cross edges, one before and one after the long edge. If the total short-edge cost is exactly 10, precisely those two edges are used and the endpoint in copy $j$ is $\tau x$. Its long distance differs from the original one by at most 10 since the pair swap distortion is 10. Thus there is no shortcut. In all other cases the total short-edge cost is at least 15 (integer multiples of 5); the possible difference of the two long distances with the same anchor across all endpoint labels and copies is at most $2\cdot6=12$. Again no shortcut. A zero-long-edge endpoint-to-anchor path is impossible.
These cases exhaust pairs of distinct vertices in a copy. Thus the copies are isometric. The matching edges themselves ensure each pairwise Hausdorff distance is at most 5, and the GH lower bound is 5, so all are exact. This proves the other pointwise nonimplication.

## The other implication and the earlier counterexample

The implication $C\Rightarrow H$ is already refuted by the spaces used in Ivanov and Tuzhilin's 2016 Example 3.6 [IT16a]. To make the connection explicit, label three metric spaces $X,Y,Z$ by $a,b,c$. Take their ordered side lengths $(d(a,b),d(b,c),d(a,c))$ to be
$$
X=(8,22,29.5),\qquad Y=(11.5,18,29),\qquad Z=(12,21.5,33).
$$
These satisfy the triangle inequalities. The identity correspondence has distortion 4 on each pair; no other correspondence of distortion at most 4 is possible. Indeed, a nonbijective correspondence has distortion at least 8, and a nontrivial permutation of the three vertices moves an edge between the short, middle and long ranges, which are separated by gaps greater than 4. Thus the pairwise Gromov–Hausdorff distances equal 2, and the diagonal three-coordinate relation proves $C$.

If an exact common ambient existed, the pairs within distance 2 would necessarily be the identity correspondences, by the distortion bound above. The ambient path
$$
a_Z\longrightarrow a_X\longrightarrow b_X
\longrightarrow b_Y\longrightarrow c_Y\longrightarrow c_Z
$$
would have length at most $2+8+2+18+2=32$, strictly less than the intrinsic $d_Z(a,c)=33$. This contradicts the triangle inequality. Hence $H$ fails. This argument uses precisely the three spaces of [IT16a, Example 3.6], where they establish the failure of a minimal-filling property of Gromov–Hausdorff space, rather than a new construction.

Petrunin's [P23] Exercise 5.13 and its semisolution (already present in arXiv:2007.09846v5 of 13 August 2022, pp. 47 and 79) give the opposite-to-Conjecture-2 assertion and suggest varying segment lengths in the max-metric product of a small interval with a finite cyclic metric space. Here is why the construction route also gives a qualitative obstruction to Conjecture 3. Take spaces consisting of intervals of lengths at most $\varepsilon$ above the same finite metric base $B$, with fixed distances $d_B$ between distinct fibers, and ordinary distances within fibers. Assume the smallest positive base distance exceeds $2\varepsilon$, and distinct base distances differ by more than $\varepsilon$. These conditions can be imposed by taking the intervals sufficiently short. Matching corresponding fibers by interval scaling shows that every pair has minimum distortion at most $\varepsilon$. Any such low-distortion optimal correspondence induces a permutation of the fibers: two points of one fiber cannot be matched into different fibers, or vice versa, because then their distance changes by more than $\varepsilon$. The induced permutation preserves the base distances. The restriction to each matched pair of intervals is surjective in both coordinates, so its distortion is at least the absolute difference of their lengths. If a compatible optimal triple relation exists, its three induced fiber permutations are consistent, since every fiber appears as a projection of some tuple. Relabel the fibers consistently using these permutations and embed all intervals with common midpoints in the same $\ell^\infty$-product of an interval and $B$. For any pair the Hausdorff distance is at most half the maximum length difference across matched fibers, hence at most the Gromov–Hausdorff distance. It is also at least that distance, so this gives an exact common ambient. Consequently a common-ambient counterexample obtained by the indicated separated-fiber construction also refutes compatible optimal correspondences. This is a direct implication for Petrunin's construction method, not an attribution of an explicit statement of Conjecture 3 to him.

Together with the reverse counterexample of Theorem 1, this establishes the pointwise independence asked about in the 2021 preprint. The qualitative universal negations are not claimed as new.

## A sharp simultaneous approximation factor

**Theorem 2.** For any nonempty compact triple, the two requirements in Conjectures 2 and 3 can be met with a multiplicative factor two in the pairwise Hausdorff distances and projected distortions, respectively. Neither factor can be reduced uniformly.

*Proof.* First take the four labels $a,b,c,d$ with metric $d_v$ given by
$$
d_v(a,b)=100,\quad d_v(c,d)=130,\quad
d_v(a,c)=110+v_1,\quad d_v(b,c)=110-v_1,
$$
$$
d_v(a,d)=120+v_2,\qquad d_v(b,d)=120-v_2 .
$$
Use the three vectors $v_A=(3,-1), v_B=(-1,3),v_C=(-1,-1)$ to define the respective spaces $A,B,C$. All nonzero distances belong to $[100,130]$, so the triangle inequalities hold. The base metric $d_0$ has only the identity and $\tau=(a\,b)$ as isometries: edges of lengths 100 and 130 distinguish the two pairs, and lengths 110 and 120 prevent exchanging $c,d$. A correspondence of distortion less than 4 is bijective. A permutation other than the two base isometries mismatches two base distances differing by at least 10; the perturbations of size at most 3 on either side leave distortion at least 4. For every pair of our three vectors, the identity has distortion $\|v_i-v_j\|_\infty=4$ and the swap has distortion $\|v_i+v_j\|_\infty=2$. Thus every pair has Gromov–Hausdorff distance 1, and its only correspondence of distortion less than 4 is the graph of the swap.

If each pair had Hausdorff distance less than 2 in a common ambient, the pairs within that Hausdorff radius would form the swap correspondence. In particular
$$
d(a_A,b_B)<2,\quad d(b_B,a_C)<2,\quad d(a_C,b_A)<2,
$$
which yields the impossible $d_A(a,b)<6$. Likewise, a three-coordinate relation with all projected distortions less than 4 would require the three swaps to be compatible, contradicting surjectivity onto the label $a$ as in Theorem 1. This proves both lower bounds.

For the upper bounds on an arbitrary compact triple put $\delta_{ij}=d_{GH}(X_i,X_j)$, and relabel so that $\delta_{23}$ is largest. Take optimal compact pair realizations for $(1,2)$ and $(1,3)$, and glue their isometric copies of $X_1$ together. The standard metric amalgam preserves within-piece distances and assigns cross-piece distances
$$
d(u,v)=\min_{x\in X_1}(d(u,x)+d(x,v)).
$$
Compactness gives the minimum and ensures positivity for distinct quotient points. The triangle inequality follows by concatenating paths through the common subset, whose identical intrinsic metric prevents excursions into the other piece from shortening distances. The resulting space is compact (a union of two compact pieces). Pairs of distance zero may have coinciding copies. Its first two Hausdorff distances are exact, and
$$
d_H(X_2,X_3)\le\delta_{12}+\delta_{13}\le2\delta_{23}.
$$

Similarly take optimal correspondences $C_{12},C_{13}$. Their fiber product
$$
R=\{(x,y,z):(x,y)\in C_{12},\ (x,z)\in C_{13}\}
$$
projects exactly to $C_{12},C_{13}$. Its remaining projection is a correspondence because both initial correspondences project onto $X_1$. Comparing two pairs of the latter projection by inserting the distance between their two witnesses in $X_1$ yields
$$
\operatorname{dis}e_{23}(R)\le
\operatorname{dis}C_{12}+\operatorname{dis}C_{13}
=2(\delta_{12}+\delta_{13})\le4\delta_{23}.
$$
The usual lower bounds are $\delta_{ij}$ for Hausdorff and $2\delta_{ij}$ for distortion, also when a distance is zero. This completes the proof. The upper argument is standard gluing and composition; the sharp factor is a quantitative companion.

## Related work

The closest general-position chart of Ivanov and Tuzhilin [IT16b] uses distinct base edge lengths; in the four- and six-point examples the base has an interchangeable pair of vertices. Their earlier minimal-filling example [IT16a] supplies the other pointwise nonimplication as explained above. In shape matching, multiway correspondence distortion and cycle-consistency, including the particular difficulty of bilateral symmetries, were already studied by Cosmo, Rodolà, Albarelli, Mémoli and Cremers [CRAMC17, Equations (3)--(6) and Figure 4]; their optimization of partial multiway matches does not give the present fixed-triple common-ambient counterexample. 

The original source [MW21, Corollary 3.26] realizes finite collections lying along one Gromov--Hausdorff geodesic. The later arboreal distance of Mémoli, Rodríguez-Martín and Wan [MRW26, Lemma 6.20 and Theorem 6.21] treats compact metric trees and exact realization on consecutive pairs or along arboreal geodesics, rather than unrestricted simultaneous realization of all three pairs. Vikhrov [V25] instead considers failure of optimal realizations for individual pairs among general, possibly noncompact metric spaces; here each pair is finite and has an attained optimum. The scope of the relationship question is the 2021 author preprint, §6, p. 46; the corresponding 2023 version of record was not available in full for comparison.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the priority distinctions within the stated scope. No formalization or human review is claimed.

## References

- [MW21] F. Mémoli and Z. Wan. *Characterization of Gromov-type geodesics*. Differential Geometry and its Applications 88, 102006 (2023); [doi:10.1016/j.difgeo.2023.102006](https://doi.org/10.1016/j.difgeo.2023.102006), [arXiv:2105.05369v1](https://arxiv.org/abs/2105.05369v1) (11 May 2021), [v2](https://arxiv.org/abs/2105.05369v2), §6 p. 46.
- [BBI01] D. Burago, Y. Burago and S. Ivanov. *A Course in Metric Geometry*. Graduate Studies in Mathematics 33, American Mathematical Society, 2001. [doi:10.1090/gsm/033](https://doi.org/10.1090/gsm/033).
- [IIT16] A. Ivanov, S. Iliadis and A. Tuzhilin. *Realizations of Gromov–Hausdorff Distance*. [arXiv:1603.08850v1](https://arxiv.org/abs/1603.08850v1) (2016).
- [IT16a] A. O. Ivanov and A. A. Tuzhilin. *Gromov–Hausdorff Distance, Irreducible Correspondences, Steiner Problem, and Minimal Fillings*. [arXiv:1604.06116v1](https://arxiv.org/abs/1604.06116v1) (2016), Examples 2.12 and 3.6.
- [IT16b] A. O. Ivanov and A. A. Tuzhilin. *Local Structure of Gromov–Hausdorff Space near Finite Metric Spaces in General Position*. [arXiv:1611.04484v1](https://arxiv.org/abs/1611.04484v1) (2016).
- [P23] A. Petrunin. [*Pure Metric Geometry*](https://doi.org/10.1007/978-3-031-39162-0). SpringerBriefs in Mathematics, 2023; [arXiv:2007.09846v5](https://arxiv.org/abs/2007.09846v5) (13 August 2022), Exercise 5.13 pp. 47 and 79.
- [CRAMC17] L. Cosmo, E. Rodolà, A. Albarelli, F. Mémoli and D. Cremers. *Consistent Partial Matching of Shape Collections via Sparse Modeling*. Computer Graphics Forum 36, 209–221 (2017; first published 2016). [doi:10.1111/cgf.12796](https://doi.org/10.1111/cgf.12796).
- [MRW26] F. Mémoli, S. Rodríguez-Martín and Z. Wan. *The Arboreal Gromov–Hausdorff Distance*. [arXiv:2612.10009v1](https://arxiv.org/abs/2612.10009v1) (2026), Lemma 6.20 and Theorem 6.21.
- [V25] A. A. Vikhrov. *The problem of constructing geodesics in the Gromov–Hausdorff class: optimal Hausdorff realizations does not exist in general case*. Chebyshevskii Sbornik 26(2), 49–60 (2025). [doi:10.22405/2226-8383-2025-26-2-49-60](https://doi.org/10.22405/2226-8383-2025-26-2-49-60).
