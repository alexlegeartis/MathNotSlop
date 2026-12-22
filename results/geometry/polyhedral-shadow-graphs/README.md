# Two Answers About Polyhedral Shadow Graphs (2011)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md).

[PDF](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

## Original questions

A convex polyhedron's facet-normal directions define great circles on the unit sphere. Its shadow graph \(G_S\) is the adjacency graph of the chambers, labelled by the number of sides of the orthogonal shadow in every chamber. In [Joseph O'Rourke's 2011 post](https://mathoverflow.net/q/55124), Question (2) asks:

> Does \(G_S\) determine … the \(f\)-vector?

Question (4a) asks about his labelled graph for the regular tetrahedron:

> Are all the \(P\) that yield the \(G_S\) illustrated above tetrahedra?

The answers are no and yes, respectively. We do not classify general shadow graph fibers.

## Equal shadows, different face counts

Let \(U(t)=\min(1-|t|,1/2)\) for \(|t|\le1\), and \(L_1=0,\ L_2(t)=|t|-1,\ L_3=-U\). Write \(P_{ij}\) for the region with \(|y|,|z|\le1\) and \(L_i(y)+L_j(z)\le x\le U(y)+U(z)\). This is the Minkowski sum of the corresponding polygons in the \(xy\)- and \(xz\)-planes. Their edge counts are \(3+i\) and \(3+j\), and they have no shared edge direction. Generic projected edges from the two polygons stay nonparallel, so the shadow of each sum has \(6+i+j\) sides in each chamber.

The roof contributes nine normals \((1,a,b)\) with \(a,b\in\{-1,0,1\}\), and the \(ij\) floor normals lie on a subset of those same lines. The four side facets add just two lines, along \(e_y\) and \(e_z\). The upper and lower grids have \(16\) and \((i+1)(j+1)\) vertices and share only the four box corners. Thus \(P_{22}\) and \(P_{13}\) have literally the same eleven great circles and ten sides in every chamber, but their \(f\)-vectors are \((21,36,17)\) and \((20,34,16)\).

## The tetrahedral graph

The chamber graph embeds isometrically in the sign cube. Two graph edges flip the same sign exactly when the two sums of opposite endpoint distances differ. This recovers the sign coordinates from the graph. Every shadow side corresponds to an edge whose incident facets have opposite signs. The cut count is therefore an even quadratic polynomial on the sign cube with constant coefficient \(E/2\).

The regular tetrahedron realizes fourteen of the sixteen four-coordinate sign patterns. After aligning signs, the difference between its polynomial and that of any polyhedron with the same labelled graph is supported on the two excluded antipodes and is even. A nonzero such function has a nonzero fourth-degree coefficient. The difference must vanish, so the other polyhedron has six edges and hence is a tetrahedron.

## Related Work

[Hasan–Lubiw (2008)](https://doi.org/10.1016/j.comgeo.2007.05.002) characterize constant shadow sizes. [Buffière–Pournin (2025), Theorem 4.2 and Corollary 4.5](https://arxiv.org/abs/2307.11366) give a shadow count using normal cones and an addition rule for sums with disjoint edge directions. [Cousaert (2026), Theorem 1.2](https://arxiv.org/abs/2601.13095v2) gives a higher-dimensional characterization for planar projections. The [earlier SLOP note on Shephard](../../discrete-geometry/shephard-equiprojective-construction/) also uses polygon sums. The two results here compare the full labelled shadow graph, not only the number of sides of equiprojective shadows.

## AI Usage

OpenAI Dot designed the two sums with identical normal-line arrangements, derived their face counts, and proved tetrahedral recognition by recovering signs and comparing the resulting cut polynomials. It drafted the note and checked the primary and related literature. No computer certificate or Lean verification is used.

## AI Reviewers

An independent OpenAI reviewer checked both the equal-arrangement counterexample and the tetrahedral recognition argument, including facet and shadow counts and the sign recovery from the chamber graph.
