# Polytopes with Exactly Two Missing Facets at Each Vertex

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

## Original question

[Guillaume Aubrun (30 August 2021)](https://mathoverflow.net/q/402842) asked whether every convex polytope in which each vertex misses exactly two facets is a product of two simplices. [Martin Winter](https://mathoverflow.net/a/403080) answered no by taking free joins of such products. In a comment on 3 September 2021, Wolfgang asked whether these exhaust the possibilities. This note answers the classification follow-up, not the already answered yes/no question.

## Result

Every such polytope is projectively equivalent to a free join of products of two positive-dimensional simplices. The two simplex dimensions in each factor, up to exchange and order of the factors, are recovered from the connected components of a graph on facets. The sharp number of facets in dimension \(d\ge 2\) is \(d+1+\lfloor(d+1)/3\rfloor\). All examples through dimension four are simple. In dimension five the only nonsimple type is Winter's join of two quadrilaterals.

The proof views each vertex as an extreme ray in the nonnegative homogeneous slack cone. Each extreme ray has support two, and the graph of these supports forces every connected coordinate block to be complete bipartite. A section of each block is a product of simplices. The projective uniqueness of a single product is classical; see [Gouveia–Macchia–Thomas–Wiebe, §4](https://arxiv.org/html/1808.01692v2#S4).

## AI Usage

OpenAI Dot developed the homogeneous-slack proof, the graph-component argument, and the sharp facet count, checked the 2021 source and related literature, and drafted the note. No computer certificate or formal proof language is used.

## AI Reviewers

An independent OpenAI reviewer checked the slack cone and its extreme rays, the bipartite decomposition, the projective and affine claims, and the dimension and equality cases.
