# Triangle-minimal arrangements are not determined by their triangles (2001)

Alexey Kravatskiy

**Question (Q2).** Does the triangle-incidence graph determine a projective pseudoline arrangement with the minimum number of triangular faces? This is Question (Q2), p. 189, of [Forge and Ramírez Alfonsín (2001)](https://doi.org/10.1016/S0012-365X(00)00185-0). The graph records the three supporting pseudolines of each triangular face. By Levi's lower bound, the minimum for an arrangement of \(n\) projective pseudolines is \(n\).

**Answer.** No. Two non-isomorphic simple arrangements of eleven projective pseudolines have eleven triangular faces and isomorphic triangle-incidence graphs.

## Certificate

Start with ten affine wires in order \(0,\ldots,9\). Digit \(j\) swaps positions \(j-1,j\) from zero. Concatenate the three blocks in each row:

| Arrangement | First block | Second block | Third block |
|---|---|---|---|
| A | 987675849382716 | 545362789765647 | 538675465678978 |
| B | 789876545362718 | 976564753864275 | 643545678978678 |

Both words cross every pair exactly once and reverse the order. Draw the crossings successively inside a disk, with the paired wire ends antipodal. In the antipodal quotient of the boundary, the boundary becomes the actual projective line at infinity, labelled 10. The resulting eleven-line arrangements are simple.

| Arrangement | Triangles | Quadrilaterals | Pentagons | Hexagons |
|---|---:|---:|---:|---:|
| A | 11 | 39 | 5 | 1 |
| B | 11 | 38 | 7 | 0 |

These are all faces. The permutation from \(B\)'s line labels to \(A\)'s, in order of labels \(0,\ldots,10\), is
\[
(1,9,10,8,2,6,4,5,7,3,0).
\]
It maps the eleven triangle triples of \(B\) to those of \(A\). The latter are \(\{0,1,3\},\{0,4,5\},\{1,4,6\},\{3,4,7\},\{2,6,7\},\{2,3,8\},\{5,7,8\},\{5,6,9\},\{1,2,10\},\{0,9,10\},\{8,9,10\}\). The different face-size vectors exclude an isomorphism of the arrangements.

## How to replay the certificate

Index an affine face by the prefix of wires before it in the vertical order, represented by a ten-bit mask. Each mask occurs on an interval of sweep positions: for every wire in the mask and every wire outside, their required relative order holds over a half-interval because they cross once. The intersection of these conditions is an interval. The projective faces are exactly these affine faces, since the line at infinity is included.

At the crossing of \(a,b\), let \(S\) be the prefix before both wires. The crossing vertex appears in the four face masks \(S\), \(S\cup\{a\}\), \(S\cup\{b\}\), \(S\cup\{a,b\}\). Give each of these the vertex label \(\{a,b\}\). At the crossing of line \(i\) with infinity, give the label \(\{i,10\}\) to the two prefixes bordering \(i\) in the initial order and their complements in the final order. These are all projective vertices and incident faces. Count each face's distinct vertices to obtain its size. For a triangular face, the union of the three pairs gives its supporting pseudolines.

The integer checker carries out these operations, checks validity of both words and the incidence permutation, and cross-checks the face sizes by single-sign adjacency.

## Related work

The original Lemma 4.2 gives non-reconstruction without requiring triangle minimality. [Roudneff (1988)](https://doi.org/10.1007/BF02187900) proved that a triangle-minimal straight-line arrangement is necessarily simple. [Ramírez Alfonsín (1998)](https://doi.org/10.1016/S0020-0190(98)00125-2) constructed a triangle-minimal straight-line arrangement with no pair of triangles sharing a vertex. [Rote's NumPSLA (2026)](https://doi.org/10.4230/LIPIcs.SOCG.2025.18) enumerates small pseudoline arrangements, and [Parpalak–Utkin (2026)](https://arxiv.org/abs/2607.29236v1) enumerate arrangements with the maximum number of triangles. Neither the stretchability of these examples nor the smallest possible order is asserted.

**AI usage.** Posted by Alexey Kravatskiy for [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/). OpenAI Dot, using Astra 6.3 Max, assisted in finding and checking the example and preparing the exposition. OpenAI Dot also carried out an independent replay.
