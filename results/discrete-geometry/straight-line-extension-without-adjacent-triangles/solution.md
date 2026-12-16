# An obstruction to extending a straight-line arrangement without adjacent triangles (1989)

Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original Question

Ljubić, Roudneff and Sturmfels construct a projective arrangement of twelve straight lines in which no two triangular faces share a vertex (Theorem 2). They also study what happens when one adds curves to an arrangement. In [§4, p. 29 (1989)](https://doi.org/10.1016/0097-3165(89)90003-4), their Theorem 4 states that a simple arrangement without adjacent triangles can be extended by one pseudoline without introducing any. Their Theorem 5 considers adding three pseudolines to decrease the number of adjacent pairs. After stating both results, they ask:

> It would be interesting to know whether similar extension theorems hold also for arrangements of (straight) lines.

We address the one-line question for a fixed arrangement: can we add a straight line without moving the old lines, while keeping the arrangement simple and its triangles disjoint at the vertices? The answer is no. This does not settle the three-line question in the source or the one-line question if the old lines can be moved.

**Theorem.** There is a simple arrangement of fifteen straight lines in the real projective plane with no two triangular faces sharing a vertex, for which every single straight line preserving simplicity produces at least one pair of triangular faces with a common vertex.

## The arrangement

Use the zero-based normals below, with line i defined by the vanishing of the form v_i:
```
 0 (   -1,  -1,    1)      8 (  -1,  82,  -1)
 1 (    1,   0,    0)      9 ( -15,  -2,   1)
 2 ( 5000, 500,    1)     10 (   0,   0,   1)
 3 (    0,   1,    0)     11 ( -11, -18,  10)
 4 (   60,  90,   -1)     12 ( 222,  87, -89)
 5 (   80,  81,   -1)     13 (  43,  -1, -32)
 6 (  160,  15,   -1)     14 ( 500,  60, -11)
 7 (   82,  10,   -1)
```
The first twelve forms were obtained using the realization-inequality scheme in the 1989 paper. They are not a transcription of that paper's Table I. The last three were found by iterating finite straight extension and then simplifying the coordinates. Nothing in the verification relies on stretchability tests or an exact transcription of the older example.

## Triangle test

Choose three normals \(v_i,v_j,v_k\) in a simple arrangement of at least four lines. In the coordinates \(y=(v_i\cdot x,v_j\cdot x,v_k\cdot x)\), a region of those three lines is a signed open orthant modulo simultaneous sign reversal. A fourth form cannot meet that open orthant if and only if its three coefficients, after applying the orthant signs, have a common sign. All coefficients are nonzero by simplicity. If some corrected coefficients have opposite signs, varying the three positive orthant coordinates shows that the fourth form vanishes inside. Thus the three lines support a triangular face precisely when the coefficient sign triples of all other forms agree up to simultaneous sign reversal. There is at most one such projective face per triple of lines.

The coefficients of \(v_h\) in the indicated basis have numerators
\[
  [hjk],\qquad [ihk],\qquad [ijh],
  \quad\text{where }[abc]=\det(v_a,v_b,v_c),
\]
and common denominator \([ijk]\). Thus for every \(h\notin\{i,j,k\}\) compare the pair
\[
  \left(\operatorname{sgn}([hjk][ijh]),\
        \operatorname{sgn}([ihk][ijh])\right).
\]
Two distinct triangular faces occupy a common vertex exactly when two of their three supporting lines agree: in the simple arrangement every vertex lies on exactly two lines. If \(m_{ij}\) is the number of triangular faces using both \(i\) and \(j\), the adjacent-pair count is \(\sum_{i<j}\binom{m_{ij}}2\), since distinct supports share at most one pair.

## Exhausting straight extensions

An additional line with normal \(h\) preserves simplicity exactly when \(h\) avoids the 105 lines in its parameter projective plane given by \((v_i\times v_j)\cdot h=0\). The signs \(d_{ij}=\operatorname{sgn}\det(v_i,v_j,h)\), with antisymmetry in \(i,j\), determine every triangle test involving the new line. A preexisting triple retains its triangular face when its common pair from the preceding test equals \((d_{jk}d_{ij},-d_{ik}d_{ij})\). A triple \(\{i,j,\mathrm{new}\}\) is triangular if and only if \((d_{kj}\operatorname{sgn}[ijk],d_{ik}\operatorname{sgn}[ijk])\) is independent of the old index \(k\notin\{i,j\}\). These are substitutions into the determinant criterion, not extra restrictions on extensions.

Here is an exact enumeration of the sign words, including multiple intersections in the parameter arrangement. Use one primitive homogeneous representative \(p\) of each parameter vertex, obtained by crossing two distinct parameter-line normals. For each parameter line through \(p\), with normal \(a\), put \(u=a\times p\), and record the four sign words of
\[
  h=p+s\varepsilon u+t\varepsilon^2 a,\qquad s,t\in\{-1,1\},
\]
for sufficiently small positive \(\varepsilon\). No sample \(\varepsilon\) is needed: for each normal evaluate the first nonzero coefficient of its dot product with this expression. Other parameter lines through \(p\) have nonzero dot product with \(u\); if a normal were perpendicular to both \(p\) and \(u\), it would be proportional to \(a\). The two directions \(s u\) on the chosen carrier and the perturbations to its two sides therefore visit all sectors incident to this line at the vertex. Canonicalize a sign word up to simultaneous sign reversal.

This visits every chamber. The parameter normals span three dimensions (for example, the cross products of the three independent coordinate normals among the old lines). For each nonempty sign cell, its closed lift to the sphere lies in an open hemisphere: the sum of the sign-corrected normals has positive dot product everywhere on that closed lift, since all terms are nonnegative and they cannot all be zero. The lifted chamber is therefore a full-dimensional spherical polygon with a vertex, and its sign word is sampled by the local sector construction at that vertex. Each feasible word describes a single chamber since sign inequalities define a convex cone, and only the antipodal pair of cones is identified.

## Replay

The companion Python 3 program uses exact integer arithmetic. It confirms that the minimum absolute old triple determinant is 1 and that the arrangement has 23 triangular faces and no adjacent pair. The 105 parameter lines have 4,102 vertices. The program enumerates 4,287 distinct projective chamber words and checks that this equals \(1+\sum_p(m_p-1)\), the projective Euler count with \(m_p\) the number of parameter lines through \(p\). This equality follows also from \(E=\sum_p m_p\), since each projective line is a circle, and \(V-E+F=1\).

For \(k=1,\ldots,16\), the number of extension chambers producing \(k\) adjacent pairs is
```
256  413  593  634  610  531  433  279  197  167  85  50  22  10  6  1
```
No chamber produces zero. This proves the theorem. A separate integer implementation based on local sign sectors in the primal arrangement and tope adjacency gives the same histogram.

## This arrangement does admit a pseudoline extension

Encode a chamber of the spherical lift by a bit mask, with bit \(i\) set when \(v_i\cdot x>0\). Start at mask 512 and successively flip the bits
```
8, 3, 0, 4, 5, 10, 7, 2, 6, 11, 1, 14, 9, 12, 13
```
The final mask is the complementary mask. The checker verifies all the sign words using the four sectors around each old crossing. Consecutive chambers are incident along a facet, since their sign words differ in exactly one sign. All projected chambers are distinct except the initial/final one: in a sequence that flips each of the fifteen signs once, no two intermediate masks agree or are complementary. Choose interior crossing points on the shared edges, and connect them by arcs in the old chambers, to obtain a closed curve in the projective plane. It crosses each old line exactly once and has no self-intersections or old vertices, so it is a valid pseudoline extension.

Each cut old face is divided into two faces. A new triangle occurs exactly when the entry and exit edges are consecutive around that face, since then the clipped corner has its two old side pieces and one new side. The checker tests this by seeing whether the old crossing of those edges belongs to the closure of the current chamber. There are twenty untouched old triangles and five new ones, with no repeated carrier pair. Thus the negative result depends on straightness even for this same realization.

## Related Work

The relevant old question follows Theorems 4 and 5 of Ljubić–Roudneff–Sturmfels (1989), not the Grünbaum conjecture that they refuted using a 12-line arrangement. The exact fixed straight \(+1\) quantifier above follows the construction form of their Theorem 4: the proposed extension adds a single carrier to the supplied arrangement. Its validity under an abstract stretchable-extension interpretation, where the old carriers may move, is not decided here.

In [Sandro Michel Roch's 2026 dissertation, *Arrangements: Combinatorial and Computational Problems*](https://doi.org/10.14279/depositonce-25298), Section 2.3.4, printed p. 47 of the [author draft](https://page.math.tu-berlin.de/~roch/files/diss_draft.pdf#page=55), Roch identifies a gap in the old proof of the pseudoline one-extension statement. Roch's Theorem 2.21 gives an extension by sufficiently many carriers that removes adjacent triangles and that can be implemented with straight lines when the input is straight. That is not a result about adding exactly one line to a given arrangement. No earlier straight \(+1\) counterexample was located in the sources checked.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) searched for the examples and assisted with the proof and the verification code.

## AI Reviewers

A separate OpenAI Dot computation checked the chamber count and all histogram entries using exact determinants. There is no Lean formalization.
