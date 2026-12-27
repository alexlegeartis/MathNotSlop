# Unbounded greedy colors in connected square placement (2015)

## Original question

Henle and Henle, [*Squaring and not squaring one or more planes*](https://doi.org/10.61091/ojac-1006), Online Journal of Analytic Combinatorics 10 (2015), paper 6, [Section 5, p. 16](https://combinatorialpress.com/article/ojac/vol10/113.pdf#page=16), ask about placing different-sized nonoverlapping squares one at a time, each after the first adjacent to a previously placed square, and coloring on arrival by the least color not used by an adjacent earlier square:

> What is the largest color we might be forced to use?

They explicitly do not require a tiling of the plane. The preceding full-tiling question and the condition of increasing side lengths are not part of this question.

**Theorem.** For every positive integer \(k\), there is a finite sequence of axis-parallel squares of pairwise distinct positive integer side lengths, with disjoint interiors, such that every square after the first touches an earlier square along a segment, and greedy coloring in sequence order uses color \(k\) and no larger color. The construction has no extraneous point contacts and therefore also applies if any boundary contact counts as adjacency.

## Proof

Let \(G_1\) be the one-vertex rooted tree. For \(j>1\), let \(G_j\) consist of a root whose children are the roots of disjoint copies of \(G_1,\ldots,G_{j-1}\). Give the root of each copy of \(G_i\) intended color \(i\). A postorder traversal would realize these colors, but would not meet the connectivity requirement without extra attachments.

The case \(k=1\) is immediate. Fix \(k\ge2\). Prepare squares \(Q_v\) for the vertices of \(G_k\), starting with root horizontal interval \(I_r=[0,1]\) and vertical interval \([-1,0]\). Given \(Q_v\) with horizontal interval \(I_v\) of length \(\ell_v\), assign its children closed rational intervals \(I_w\) strictly inside \(I_v\), pairwise separated by positive gaps, with lengths distinct from one another and from every previously chosen length. This is possible using sufficiently short intervals in disjoint rational subintervals and avoiding a finite list of forbidden sizes. The top of each child's square is at the bottom ordinate of its parent.

Parent and child touch along the child's top edge. Incomparable vertices are separated horizontally by the first distinct intervals on their paths from the root; a nonparent ancestor is separated vertically by an intervening square of positive height. Thus the interiors are disjoint and the contact graph is exactly \(G_k\), even counting point contacts. All locations and side lengths are rational.

For each leaf \(v\), let \(x_v\) be the midpoint of \(I_v\) and \(y_v\) its bottom ordinate. The strip \(I_v\times(-\infty,y_v)\) contains no tree square, by the same separation observations. Different leaf strips are horizontally separated.

Choose a rational ordinate \(H\) below all tree-square bottoms. Put a base square \(B\) of rational side length greater than 1 with top at \(H\) and horizontal interval strictly containing \([0,1]\). It is disjoint from the tree squares and its size is distinct from theirs.

For each leaf \(v\), let \(d_v=y_v-H>0\). Choose rational \(0<\eta_v<\ell_v/2\), and an odd integer \(N_v\ge3\) sufficiently large that \(d_v/N_v<\eta_v\). Select positive rational numbers \(t_{v,1},\ldots,t_{v,N_v}<\eta_v\) summing to \(d_v\), pairwise distinct and distinct from every already selected side length (tree, base and prior columns). Such a selection exists because the equal-coordinate point lies in the relative interior of the intersection of the rational hyperplane \(\sum_i t_{v,i}=d_v\) with the open box. The finitely many forbidden equalities \(t_{v,i}=t_{v,j}\) for \(i\ne j\) and \(t_{v,i}=c\) each describe proper affine hyperplanes there; their union has empty relative interior, and rational points are dense in the sum hyperplane.

Form the attachment column \(C_{v,1},\ldots,C_{v,N_v}\) by centering these squares horizontally at \(x_v\), with vertical intervals

\[
 \left[H+\sum_{j<i}t_{v,j},\ H+\sum_{j\le i}t_{v,j}\right].
\]

The column lies horizontally strictly inside its leaf strip. Consecutive squares share a nontrivial segment; nonconsecutive ones have a positive vertical gap. The column touches \(B\) only at its bottom, its own leaf only at its top, and no other tree square. Different columns are horizontally separated. All squares thus have disjoint interiors; contacts are precisely the specified positive-length segments, and no additional point contacts occur.

Place \(B\) first, receiving color 1. Place columns one by one from bottom to top. The initial square of each column has only \(B\) as an earlier neighbor, so receives color 2. Subsequent squares each have the previous square as their only earlier neighbor, giving colors \(2,1,2,\ldots,2\). The final color is 2 because \(N_v\) is odd.

Now place the tree squares in postorder. A leaf sees its column's final color 2 and no other earlier neighbor, hence receives color 1. Any internal vertex has exactly its children as earlier neighbors, its parent not yet placed. By induction the children of an intended-color-\(j\) vertex have precisely colors \(1,\ldots,j-1\); the greedy color is \(j\). The root receives color \(k\), and no higher color occurs. Every placed square after \(B\) touches an earlier one, so each prefix is connected in the positive-length contact graph.

Uniformly dilate by a common denominator of the finitely many rational side lengths (or all coordinates). They become distinct positive integers, with every contact and placement order unchanged. This proves that no finite largest forced color exists. \(\square\)

## Related work and scope

The standard recursive binomial tree for an arbitrary Grundy number is not new. Connected sequential colorings were introduced by [Hertz and de Werra (1989)](https://doi.org/10.1016/0012-365X(89)90197-0); [Mota, Rocha and Silva (2020)](https://doi.org/10.1016/j.dam.2020.04.024) studied connected greedy orders. Here the geometric realization with distinct integral side lengths and connectivity is effected by the common base and odd attachment paths. No full tiling, increasing-size-placement bound, or optimal square count is asserted.

## AI Usage and Reviewers

OpenAI Dot developed the construction and exposition. A separate OpenAI Dot agent independently checked the exact primary question, proof and priority comparison. No human peer or formal verification is claimed.
