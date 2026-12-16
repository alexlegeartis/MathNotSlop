# A convex heptagon or a seven-vertex pseudo-triangle (2009)

**Answer.** \(p(7)=F(7,7)=21\). Here \(p(7)\) permits a pseudo-triangle with at least seven vertices, while \(F(7,7)\) requires exactly seven. Neither polygon must be empty.

Aichholzer [asked for \(p(k)\) in Problem 3.6](https://zaguan.unizar.es/record/88454/files/BOOK-2020-053.pdf#page=48) of *[Empty] [colored] k-gons: Recent results on some Erdős–Szekeres type problems* (2009), p. 47. He recorded \(21\le p(7)\le23\). The same lower bound applies to \(F(7,7)\), as also recorded by [Bhattacharya and Das, Theorem 8](https://arxiv.org/pdf/1011.0517v3#page=17). We give a direct proof of both bounds.

## Twenty-point lower bound

An independent explicit witness consists of these homogeneous integer point rows:
\[
\begin{gathered}
 (0,0,1),(0,1,401),(-19,1,403),(-49,1,532),(-65,1,501),\\
 (-105,1,194),(-107,1,137),(-134,1,252),(-140,1,204),(-367,1,15),\\
 (-373,1,1),(-474,1,63),(-476,1,2401),(-562,1,86),(-700,1,74),\\
 (-702,1,102),(-777,1,301),(-827,1,333),(-935,1,364),(-1000,1,401).
\end{gathered}
\]
The exact checker finds no convex heptagon among 77,520 seven-element subsets. There are 44 triangles containing four points. A seven-vertex pseudo-triangle must use the three corners and all four interior points of one of those triangles. Among the 15,840 cyclic orders checked there are 558 with the required signs, and all 558 cross. No triangle contains five points, which also excludes pseudo-triangles with more than seven vertices.

## Hull normalization

Suppose a twenty-one-point set avoids both polygons. By Lemma 3 of Bhattacharya–Das, every triangle contains at most four original points inside. The hull has at most six vertices. A hull triangulation gives \(21-h\le4(h-2)\), hence \(h=6\). Every triangle of hull vertices extends to a four-triangle triangulation. The other three triangles hold at most twelve points, so every hull triangle contains three or four points.

Choose hull vertex \(0\) and order all other labels by increasing angle around it. The four fan triangles from \(0\) contain fifteen points, so their occupancies are a permutation of \((3,4,4,4)\). Reflection interchanges positions 1 and 4 and positions 2 and 3, so only \((3,4,4,4)\) and \((4,3,4,4)\) are needed. The full angular order includes the other five hull vertices, whose label positions now follow from the four occupancies.

## Projective reduction for convex heptagons

Put vertex \(0\) at the origin, choosing an orientation-preserving coordinate system with every other point in \(y>0\). Transform the other points by \((x,y)\mapsto(-x/y,1/y)\). This is induced by the homogeneous matrix sending \([x:y:z]\) to \([-x:z:y]\), which has determinant \(+1\). It preserves orientation signs of finite triples by positive rescaling, preserves finite segments and convexity in the half-plane, and makes the sorted angular labels precisely the increasing horizontal order. Every triple consisting of the pivot and a pair of increasing labels has positive orientation. These facts let us test convex heptagons without explicitly listing every seven-element subset.

A cup is an increasing chain whose consecutive triples have positive orientation; a cap has negative orientation. Such a chain lies respectively below or above the chord between its endpoints. A six-vertex cup together with the pivot gives a convex heptagon: strict convexity of the cup gives positive orientation on every sorted triple in it, and the pivot at the beginning of the cyclic order preserves positive orientation. Conversely a convex heptagon containing the pivot induces such a cup.

Without the pivot, any convex polygon splits into a cup and a cap sharing horizontal extremes. Conversely, cup and cap chains with the same endpoints and otherwise disjoint vertices form a strictly convex polygon (opposite strict sides of the chord give disjoint interiors). Thus to exclude convex heptagons we forbid a six-cup; forbid a seven-cap; and for every extreme pair forbid a cup and cap of respective lengths \((3,6),(4,5),(5,4)\). These cover all other length pairs yielding seven or more vertices, because either chain can be shortened while retaining its two endpoints. The formula tracks existence of a cup or cap of length \(r\) with a prescribed first vertex and last edge; extension by one edge uses exactly its turn sign. Endpoint feasibility variables collect the flags from each possible last edge. All length variables can be assigned their exact geometric values, and the resulting clauses hold for every actual configuration without a convex heptagon.

## The two Boolean formulas

The formulas also impose the hull signs, triangle membership signs, and the occupancy constraints. For any sorted finite quadruple \(a<b<c<d\), the sequence of orientation signs
\[
abc,\quad abd,\quad acd,\quad bcd
\]
switches sign at most once. Indeed, if \(u=s_{bc}-s_{ab}\) and \(v=s_{cd}-s_{bc}\), where \(s_{ij}\) is the chord slope, the first and last signs are those of \(u,v\). The two middle signs are those of \(u+\beta v,\alpha u+v\) for \(0<\alpha,\beta<1\). This yields the eight prohibited sign patterns in the generator.

The absence of a seven-vertex pseudo-triangle is imposed only on the twenty hull triangles. For each, choose any set of four of the original interior points, condition on all four lying inside the triangle, and label them \(3,4,5,6\) in increasing angular order from its first corner. If that corner is not the pivot, the formula treats all twenty-four permutations guarded by the three consecutive positive angular signs. Since the four points are inside a triangle, their directions from that corner lie in a strict angle of width less than \(\pi\), so the three signs certify the angular ordering. After relabeling the hull corners \(0,1,2\) counterclockwise, the six local clauses are
\[
\begin{gathered}
135\lor145\lor245\lor246,\quad 135\lor\neg245\lor\neg246,\quad
246\lor\neg256,\\
\neg135\lor\neg145\lor246,\quad \neg134\lor\neg256,\quad
\neg134\lor135.
\end{gathered}
\]
They are checked by the exhaustive seven-point atlas (268 necessary patterns; 174 give a simple pseudo-triangle; the other 94 satisfy all six clauses). The global proof uses only necessity and does not assume that a Boolean assignment is realizable.

| Fan occupancies | Variables | Clauses | DIMACS SHA-256 |
| --- | ---: | ---: | --- |
| 3,4,4,4 | 50,225 | 1,083,150 | 9ef09eb7e968ac5104a246f42fd2351d74a51d03447ace41f81d65d81442e2b3 |
| 4,3,4,4 | 50,225 | 1,029,343 | ac5fc5de66c3680950b8a65531df48f924574794d6848a259831eb7d0036168a |

Both formulas are unsatisfiable. Replay with the script's `solve 3,4,4,4 all` and `solve 4,3,4,4 all` arguments, or generate DIMACS by changing `solve` to `cnf`. This excludes the two possible cases. Since emptiness is not required, the upper bound extends to larger point sets by taking any twenty-one of their points.

## Related Work

[Aichholzer, Problem 3.6, p. 47](https://publications.ist.tugraz.at/files/publications/geometry/a-ecgrr-09.pdf#page=5) reports a 20-point obstruction. [Bhattacharya–Das, Lemma 3 and Theorem 8](https://arxiv.org/pdf/1011.0517v1) give the occupancy input and distinguish exact vertex count from an at-least requirement. [Schroeder 2026, v1, Theorems 1.1 and 5.2](https://michaelschroeder.ai/research/ErdosSzekeres/erdos_szekeres_upper_bounds_v1.pdf) uses the projective cups-and-caps framework for convex heptagons and cup/cap avoidance, not pseudo-triangles. [Scheucher, §4](https://www.cgt-journal.org/index.php/cgt/article/view/12) gives a precedent for the orientation encoding. The two refutations here also impose triangle occupancy and seven-vertex pseudo-triangle clauses. The coordinates verify the already reported lower bound.

Posted by Alexey Kravatskiy. OpenAI Dot, using Astra 6.3 Max, assisted with the argument and exact checks.
