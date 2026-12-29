# Five-connectivity obstruction for a one-flip nonfan triangulation (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every strictly convex polygon on $n\ge7$ vertices, there is a nonfan triangulation whose optimal vertex connectivity after geometric biplane augmentation is exactly four. The obstruction is obtained by flipping one interior spoke of a fan and applies even when the new edges cross and the original edges may be assigned to either plane. This refutes the augmentation assertion posed by García et al. in 2015.

## Original question

A geometric graph on a finite point set in general position has straight-line edges; it is *plane* when no two edges cross except at a common endpoint. It is *biplane* when its edge set is the union of two crossing-free edge sets on the same vertices. A fan is a triangulation of points in convex position in which one vertex is adjacent to every other vertex. The relevant connectivity is vertex connectivity.

In Section 4, p. 450, of [*Geometric Biplane Graphs II: Graph Augmentation*](https://link.springer.com/content/pdf/10.1007/s00373-015-1547-0.pdf#page=24), García et al. ask whether

> every sufficiently large plane triangulation, other than the fan, can be augmented to a 5-connected biplane graph

when the new edges need not form a plane graph. This is the formulation in the 2015 journal article and the later [author version, arXiv:1702.01277v1, p. 21](https://arxiv.org/pdf/1702.01277v1#page=21). In particular, the original triangulation need not remain in one plane of the augmented graph.

## Result

**Theorem.** Let $n\ge7$ and let $v_0,\dots,v_{n-1}$ be the cyclically ordered vertices of a strictly convex polygon. Start with the fan at $v_0$. Choose $3\le k\le n-3$ and replace the diagonal $v_0v_k$ with $v_{k-1}v_{k+1}$. The resulting triangulation $T$ is not a fan. Every biplane graph containing $T$ on the same vertices has vertex connectivity at most four. The optimum is exactly four.

**Proof.** The two triangles incident to $v_0v_k$ form the convex quadrilateral with vertices $v_0,v_{k-1},v_k,v_{k+1}$, so the indicated flip is a valid triangulation flip. The center $v_0$ now has degree $n-2$; all other vertices have degree at most four, since the noncentral degrees in a fan are at most three and at most one incident edge is added at each endpoint of the flipped diagonal. Consequently no vertex has degree $n-1$ and $T$ is not a fan.

Suppose that a biplane supergraph $G$ of $T$ were 5-connected. Split its edges into two crossing-free sets, and complete each one independently to a full triangulation $Q_1,Q_2$ of the polygon. This can be done by adding the hull sides and triangulating every remaining convex cell. Their union $G'=Q_1\cup Q_2$ is biplane, since any shared edge can be assigned to one of the two layers, and is still 5-connected. The completions need not be disjoint; this is the usual two-triangulation completion from García et al., Part I, Lemma 1, and Part II, Lemma 2.

*Short cut between spokes.* Suppose that $v_0v_i\in Q_1$ and $v_0v_j\in Q_2$, or vice versa, where $2\le i<j\le n-2$ and $j-i\le2$. Delete
$$
D=\{v_0,v_i,v_{i+1},\dots,v_j\}.
$$
The set $D$ has at most four vertices. There are surviving vertices both in $L=\{v_1,\dots,v_{i-1}\}$ and in $R=\{v_{j+1},\dots,v_{n-1}\}$. Every chord $v_av_b$ with $v_a\in L$, $v_b\in R$ crosses both spokes: their endpoint order is $0<a<i<j<b$. It thus belongs to neither crossing-free triangulation. No edge of $G'-D$ connects $L$ to $R$, a contradiction to 5-connectivity. Notice that the argument works also if one or both spokes belong to both layers.

The retained interior spokes of $T$ have indices
$$
I=\{2,\dots,n-2\}\setminus\{k\}.
$$
Successive elements of this increasing list differ by one, except across the missing index, where they differ by two. Each retained spoke belongs to at least one of $Q_1,Q_2$. For any two consecutive indices of $I$, the short-cut argument forbids their spokes from belonging to different layers. The two nonempty membership sets must therefore be equal singletons: if either contained both labels, or the two singleton labels differed, we could choose opposite labels and obtain the forbidden cut. Since the list is connected by successive pairs, all retained spokes belong to one and the same layer, say $Q_1$.

The retained spokes and hull sides already triangulate the polygon apart from the single quadrilateral at the flipped spoke. Thus $Q_1$ is either the original fan or $T$. In either case every vertex other than $v_0$ has degree at most four in $Q_1$.

Every triangulation of a convex polygon on at least four vertices has at least two ears, meaning vertices of degree two. Indeed, the graph dual to its triangles across internal diagonals is connected, with $n-2$ vertices and $n-3$ edges, and hence is a tree. Each of its at least two leaves corresponds to a triangle with two hull sides, whose shared hull vertex is an ear. Distinct leaf triangles give distinct ears.

At least one ear of $Q_2$ is not $v_0$. Its only two edges in $Q_2$ are hull sides, already in $Q_1$. Its degree in $G'$ is consequently at most four, again contradicting 5-connectivity.

This proves the upper bound. García et al., Part II, Theorem 3, proves that every nonfan triangulation of at least six convex vertices can be augmented by a plane graph to a 4-connected biplane graph. Our $T$ satisfies those hypotheses. The upper and lower bounds coincide. $\square$

The family exists for arbitrarily large $n$. In particular, when $n\ge14$, there are 5-connected biplane graphs on these convex point sets by the authors' Theorem 1, but none contains this prescribed $T$.

## Related Work

The two-color cut and the ear argument are already present in García et al., Part II, Lemma 8 (author manuscript pp. 11–12), for a *full fan* and an upper bound of three. Their Part I, Lemma 1 (author manuscript p. 3), gives the completion into two triangulations that may share edges. The new step here is to remove a single interior spoke while preserving gaps of at most two between the retained spokes. Under 5-connectivity this still forces all retained spokes into one layer, and the residual quadrilateral increases the noncentral degree bound by at most one. This is an extension of the earlier proof, not a new cut or ear principle. Their Theorem 4 (Part II, author manuscript pp. 17–18) instead excludes a 5-connected augmentation by one additional *plane* graph; it does not permit crossing new edges. Their Theorem 3 gives the sharp lower bound used above.

The 2016 [memorial survey by Urrutia](https://doi.org/10.1007/978-3-319-48532-4_25), p. 286, describes connectivity results for biplane graphs constructed from scratch; its Problem 9 asks about the corresponding 3-plane questions. Its Section 7 concerns plane augmentation. The later work of [Catana et al. (2020)](https://doi.org/10.1016/j.amc.2020.125513) and [Christiansen et al. (2025)](https://doi.org/10.1007/978-3-031-75409-8_9) treats parity constraints in plane augmentation rather than the relaxed nonfan connectivity question. The geometric network construction of [Jana, Maheshwari and Roy (2022)](https://doi.org/10.1016/j.comgeo.2021.101819) concerns rectilinear shortest paths, with possible Steiner points. The explicitly verified relaxed question is the one in the 2015 version of record, also posed in the 2017 author version. Searches of the question and related formulations did not identify an earlier answer to that question; this is not a claim of exhaustive priority.

## AI Usage

OpenAI Dot developed the one-flip construction and proof, checked the original source and relevant literature, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the exact 2015 question, the treatment of shared edges, the cut argument and the degree obstruction, and the scope of the prior work. The reviewer recovered the version of record, the prior survey and the relevant citing papers. No mathematical defect was found. This was an AI review, not human peer review or formal verification.

## References

1. Alfredo García, Ferran Hurtado, Matias Korman, Inês Matos, Maria Saumell, Rodrigo I. Silveira, Javier Tejel and Csaba D. Tóth. *Geometric Biplane Graphs II: Graph Augmentation*. Graphs and Combinatorics **31** (2015), 427–452. [DOI:10.1007/s00373-015-1547-0](https://doi.org/10.1007/s00373-015-1547-0); [arXiv:1702.01277v1](https://arxiv.org/abs/1702.01277v1).
2. Alfredo García, Ferran Hurtado, Matias Korman, Inês Matos, Maria Saumell, Rodrigo I. Silveira, Javier Tejel and Csaba D. Tóth. *Geometric Biplane Graphs I: Maximal Graphs*. Graphs and Combinatorics **31** (2015), 407–425. [DOI:10.1007/s00373-015-1546-1](https://doi.org/10.1007/s00373-015-1546-1); [arXiv:1702.01275v1](https://arxiv.org/abs/1702.01275v1).
3. Jorge Urrutia. *The Mathematics of Ferran Hurtado: A Brief Survey*. In Discrete and Computational Geometry and Graphs, LNCS **9943** (2016), 277–292. [DOI:10.1007/978-3-319-48532-4_25](https://doi.org/10.1007/978-3-319-48532-4_25).
4. J. C. Catana, Alfredo García, Javier Tejel and Jorge Urrutia. *Plane augmentation of plane graphs to meet parity constraints*. Applied Mathematics and Computation **386** (2020), 125513. [DOI:10.1016/j.amc.2020.125513](https://doi.org/10.1016/j.amc.2020.125513); [arXiv:2007.11863v1](https://arxiv.org/abs/2007.11863v1).
5. Aleksander Bjørn Grodt Christiansen, Linda Kleist, Irene Parada and Eva Rotenberg. *Augmenting Plane Straight-Line Graphs to Meet Parity Constraints*. Graph-Theoretic Concepts in Computer Science, LNCS **14760** (2025), 121–135. [DOI:10.1007/978-3-031-75409-8_9](https://doi.org/10.1007/978-3-031-75409-8_9); [arXiv:2502.10066v1](https://arxiv.org/abs/2502.10066v1).
6. Satyabrata Jana, Anil Maheshwari and Sasanka Roy. *Linear-size planar Manhattan network for convex point sets*. Computational Geometry **100** (2022), 101819. [DOI:10.1016/j.comgeo.2021.101819](https://doi.org/10.1016/j.comgeo.2021.101819); [arXiv:1909.06457v1](https://arxiv.org/abs/1909.06457v1).
