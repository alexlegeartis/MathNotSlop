# A convex hexagon or a seven-vertex pseudo-triangle (2010)

**Answer:** \(F(6,7)=16\).

[Bhattacharya and Das, Theorem 8 and Figure 11(a)](https://arxiv.org/pdf/1011.0517v3#page=17) give a fifteen-point set with neither a convex hexagon nor a seven-vertex pseudo-triangle. They leave \(F(6,7)\) between 16 and 17. Neither polygon is required to be empty here. Their question appeared in the [first preprint of 2 November 2010](https://arxiv.org/abs/1011.0517v1). The 15-point lower bound is a published input; the following finite check gives the missing upper bound.

## The last hull size

Suppose sixteen points in general position avoid both polygons. No triangle can contain five points, by Lemma 3 of Bhattacharya and Das. The convex hull has at most five vertices, since any six hull vertices form a convex hexagon. With at most four hull vertices, its triangulation would leave at most two triangles to contain at least twelve interior points, impossible with at most four in each. Thus the hull contains exactly five vertices and there are eleven interior points.

Every triangle of hull vertices belongs to some triangulation of the hull pentagon. The other two triangles of that triangulation contain at most eight points together, so the first triangle contains at least three and at most four.

## Six local clauses

In a triangle with four interior points, label the triangle vertices \(0,1,2\) counterclockwise and label the interior vertices \(3,4,5,6\) in increasing angular order from vertex 0. Write \(abc\) for a positive orientation of the labeled triple and \(\neg abc\) for a negative orientation. If the seven vertices cannot form a pseudo-triangle, the following clauses must hold:
\[
\begin{gathered}
135\lor145\lor245\lor246,\qquad
135\lor\neg245\lor\neg246,\qquad
246\lor\neg256,\\
\neg135\lor\neg145\lor246,\qquad
\neg134\lor\neg256,\qquad
\neg134\lor135.
\end{gathered}
\]

The local check is exhaustive. Hull signs, containment and the angular order fix 19 of the 35 triple signs. The attached `atlas` command checks every assignment of the other 16 signs and rejects those violating the affine dependence sign rule or the rank-three Grassmann–Plücker sign rule. It retains 268 sign patterns. For each, the test traverses \(0,1,2\) in order, placing the other four vertices in all possible orders among the three side chains. It checks all seven orientation turns and every nonadjacent pair of edges. For a realizable pattern these are exactly the simplicity and convex/reflex conditions of a seven-vertex pseudo-triangle. Precisely 174 patterns have such a polygon; those are precisely the ones that violate at least one of the six clauses. No claim that every retained pattern is realizable is needed. The sorted free-mask replay writes each accepted pattern as its 35-digit binary word (lexicographic triple index 0 is the least significant bit), a colon, the pseudo-triangle bit and LF; SHA-256 is `595098e1afee387203ff701f6d1730539f762f0d61a4181cb5dcb53f65a37fba`.

## Sixteen points

Label the five hull vertices in counterclockwise order and all interior vertices in increasing angular order from hull vertex 0. The global formula imposes the necessary affine sign identities, all strict triangle memberships, at most four points per triangle, the hull conditions and its fan partitions. For each six-element subset it requires that some triangle formed by three of its vertices contains another vertex of the subset. This is equivalent to the subset not being in convex position, by Carathéodory's theorem and general position.

Impose the six local clauses only on the hull triangles incident to 0, guarded by each choice of four original points lying inside the triangle. The global angular ordering already provides the required local ordering. One does not need to impose a local condition on any other triangle. Every geometric counterexample would satisfy this formula. The generated CNF has 31,360 variables and 481,938 clauses; its SHA-256 is `24d5a4b5320e9d0634e29b4e1b502866d77859aa8cf7301feb9b906dcee1ef70`. It is unsatisfiable. The `solve` command reruns the SAT solver and `cnf` emits DIMACS. The accompanying PicoSAT trace is independently checked in reverse-unit-propagation-only mode.

Posted by Alexey Kravatskiy. OpenAI Dot, using Astra 6.3 Max, assisted with the construction and exact checks.
