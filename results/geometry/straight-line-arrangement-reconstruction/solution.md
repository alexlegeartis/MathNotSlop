# Reconstruction of projective line arrangements from triangles (2001)

Alexey Kravatskiy

The least order of two non-isomorphic projective pseudoline arrangements with the same triangle-incidence graph is seven. With the additional requirement that both arrangements are simple, the least order is nine. Both thresholds are attained by straight lines.

The triangle-incidence graph has the lines and triangular faces as its parts, with an edge when a line supports a side of a triangle. Forge and Ramírez Alfonsín proved that this graph distinguishes arbitrary arrangements of three through six lines and simple arrangements of three through seven lines. Their Lemma 4.2 gives non-isomorphic pairs for all orders at least ten. On p. 189 of [*On reconstructing arrangements from their sets of simplices*](https://doi.org/10.1016/S0012-365X(00)00185-0), they ask:

> (Q1) Is Lemma 4.2 true with \(7\leq n<10\) and/or \(\mathcal A_n\) and \(\mathcal A'_n\) realizable?

**Theorem.** For every \(n\geq7\) there are two non-isomorphic arrangements of \(n\) real projective straight lines with isomorphic triangle-incidence graphs. They can both be simple if and only if \(n\geq9\).

## Four straight-line pairs

At order seven use \(L_i:y=ix+b_i\), \(i=0,\ldots,5\), and \(L_6\) at infinity. Use the two intercept vectors
\[
(0,-1,0,-1,0,-1),\qquad (0,2,0,-3,0,-5).
\]
At order eight add \(4y=7x-2\) to the first arrangement and \(y=2x+5\) to the second, with label 7. The maps on labels from the first triangle graph to the second are
\[
(2,5,6,1,4,3,0),\qquad (5,4,1,6,3,2,7,0),
\]
respectively. In each tuple the entries are the images of successive labels, starting from 0.

At order nine use \(L_i:y=m_i x+b_i\) for \(i=0,\ldots,7\) and \(L_8\) at infinity, where
\[
m=(0,4,8,10,13,15,19,21),\qquad b=(-10,\pm1,-4,-4,0,-18,0,8).
\]
At order ten use \(\mathcal A(s)\) with \(L_i:y=ix+b_i\), \(i=0,\ldots,9\), and
\[
b=(s,-12,12,0,-14,8,-16,-20,18,0),\qquad s=\pm1.
\]
The identity on labels gives the triangle-incidence isomorphism at each of these two orders, and both pairs are simple.

| Order | First: \((p_3,p_4,p_5,p_6)\) | Second: \((p_3,p_4,p_5,p_6)\) |
|---:|:---:|:---:|
| 7 | \((11,6,3,0)\) | \((11,7,1,1)\) |
| 8 | \((13,10,3,1)\) | \((13,10,3,0)\) |
| 9 | \((14,15,6,2)\) | \((14,15,6,2)\) |
| 10 | \((15,24,3,4)\) | \((15,23,5,3)\) |

There are no faces of other sizes. At order nine, the numbers of triangles whose three neighboring faces have sizes \(4,4,6\) are 3 and 7. This distinguishes the two nine-line arrangements even though their face counts agree.

For an exact replay, at each homogeneous vertex \(v\) keep the nonzero signs of the line normals on \(v\). For each incident line with normal \(a_i\), choose any line with normal \(a_p\) not through \(v\). The two local rays are represented by \(v\pm\epsilon(a_i\times a_p)\) for sufficiently small positive \(\epsilon\). Along each ray fix the signs of the other lines and complete the sign at \(i\) both ways. This gives the two faces bordering the ray. Record the vertex and side \(i\) for both completed signs, identifying each complete sign vector with its negative. Every chamber is represented by a convex polygon in a spherical lift, so its number of distinct side labels is its number of sides. The checker implements this procedure using integers, including when more than two lines pass through a vertex. The neighbors of a face along its sides are the sign classes obtained by changing the corresponding signs.

For the ten-line pair, the sole triple whose determinant changes sign is \(J=\{0,3,9\}\). Every determinant is affine in \(s\), so the only degeneracy for \(-1\leq s\leq1\) is its concurrence at \(P=[0:0:1]\) when \(s=0\).

## Why simple order eight is impossible

The complete [Finschi catalogue](https://finschi.com/math/om/) gives 135 simple projective types at order eight: these correspond to the 135 uniform rank-three oriented matroids on eight elements up to relabelling and reorientation. We give 135 independently generated reduced words for seven wires and certify that their triangle-incidence graphs are distinct. The known count implies these examples exhaust the projective types.

A word checks all 21 pairs of wires for a unique adjacent swap, beginning in increasing order and ending in reverse order. Draw the swaps in sequence as a wiring diagram and identify the ends antipodally, with the image of the disk boundary as the eighth line. The affine faces are exactly the order-prefix masks seen during the sweep. For \(i<7\), adjacency across wire \(i\) changes bit \(i\). Adjacency across infinity corresponds to complementing all seven bits, since the affine face representatives choose the same side of that line in the spherical lift. The verifier extracts the triples from these adjacencies. It canonically relabels the triangle-incidence graph within degree classes of each connected component, allowing exchanges of the two parts in cubic components, and obtains 135 distinct graphs.

The previously published theorem excludes non-simple collisions below seven and simple collisions below eight. Thus the explicit pairs and the order-eight certificate yield both claimed thresholds.

## Extension to every \(n\geq 10\)

Let \(C\) be the face containing \(P\) in the arrangement of the seven fixed lines with labels outside \(J\). In the spherical lift containing the representative of \(P\) with \(Z>0\), sign their normals \(a_i\) so that \(a_i\cdot P>0\). The sum \(g=\sum_{i\notin J}a_i\) is strictly positive on that lift of the closed face: each summand is nonnegative, and the spanning normals cannot all vanish at a unit vector. Thus the line with normal \(g\) avoids the closure of \(C\).

Add \(n-10\) distinct rational lines close enough to this line that every one still avoids \(C\)'s closure. Choose them successively at \(s=0\) avoiding the finitely many pencils through existing intersection points, so there are no new triple concurrences. For sufficiently small rational \(\delta>0\), only the determinant on \(J\) changes sign from \(-\delta\) to \(\delta\).

Apply the vertex-sign rule to the enlarged arrangements. A vertex of a pair not contained in \(J\) has unchanged incident sign classes throughout this switch. A vertex of a pair contained in \(J\) stays in \(C\) for sufficiently small \(|s|\), and all its incident faces lie inside \(C\). All vertex lists outside \(C\) are therefore unchanged. Inside \(C\), the added lines have no effect, while the base arrangements at \(s=\pm\delta\) have the same sign data as at \(s=\pm1\), respectively. The distinct face vectors and identical triangle triples are preserved. This proves the theorem.

## Related Work

The local switch in the original proof of Lemma 4.2 already changed \((p_4,p_5,p_6)\) by \((-1,2,-1)\); the order-ten construction gives straight-line coordinates, and the extension preserves this pattern at every larger order. Günter Rote's [NumPSLA](https://doi.org/10.4230/LIPIcs.SOCG.2025.18) (2026) enumerates small arrangements and order types. Parpalak and Utkin [enumerate triangle-maximal pseudoline arrangements](https://arxiv.org/abs/2607.29236v1) (2026), an extremal problem. The theorem answers Question (Q1), including its realizability condition. It does not address (Q2) on triangle-minimal arrangements or (Q3) on connectivity.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) assisted with the search, proofs, certificate, and exposition.

## AI Reviewers

OpenAI Dot independently verified the four straight-line pairs by a second exact sector enumeration.
