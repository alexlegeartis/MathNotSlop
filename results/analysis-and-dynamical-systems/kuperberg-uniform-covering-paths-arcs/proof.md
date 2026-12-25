# Uniform covering paths need not give uniform covering arcs

**Question.** Houston Problem Book, Problem 57, W. Kuperberg (26 September 1973): "Is it true that each uniformly pathwise connected continuum is uniformly arcwise connected?" The [archived author source](https://web.archive.org/web/20191230013410id_/http://web.mst.edu:80/~ingram/Houston_Problem_Book.tex) defines a uniform family by a common number of consecutive subintervals of image diameter at most ε for every ε>0. For each fixed pair of endpoints, the path family must cover the whole space and the arc family must cover the union of all arcs joining that pair.

**Theorem.** A compact connected counterexample exists in R³.

**Proof.** Set o=0,p=e₃,q=−e₃. In the vertical half-plane of azimuth 1/n use polar angle φ from p. Let η_n=1/(10n), and subdivide [π/2−η_n,π/2+η_n] into 4n equal angular intervals. The radial p–q graph A_n has radius one outside the window, alternating radii one and two at its grid vertices, linear radial interpolation inside. Add the spokes from o to every grid vertex and the diameter [p,q], giving G_n. Add G_0, the unit semicircle in azimuth zero, the diameter, and central radial segment of length two. The union X is compact (any sequence of pages tending to zero azimuth accumulates in G_0), connected since all pages meet o, and distinct pages meet only at the diameter.

Any point is connected to o by a path of length ≤5, using a spoke then at most one segment of the radial graph, or an endpoint and a unit semicircle portion. Thus for fixed a,b, the paths a→o→z→o→b over all z∈X have length≤20; constant-speed parametrizations give a uniform covering family.

Let z_n be the central grid vertex of A_n. Every p–q arc through z_n has a subarc from p or q avoiding o. Page n off the axis is relatively clopen in X minus the axis and its closure meets the axis only at p,q,o. The subarc cannot meet the opposite endpoint, revisit its starting endpoint, or pass through o, so enters page n directly from its starting endpoint and stays there. With o removed, spokes are dangling edges on A_n, forcing the corresponding half of A_n. Its 2n+1 successive alternating grid vertices have consecutive distance≥1. At ε=1/2, each partition piece can contain at most one such vertex, so at least 2n+1 pieces are necessary. Since z_n is on some p–q arc for every n, any arc family covering their union lacks a uniform partition bound. QED.

**AI Usage.** OpenAI Dot developed the oscillating-page example and recovered the original definitions.

**AI Reviewers.** Separate OpenAI Dot review checked source, compactness, path cover and mandatory arc. No human or formal verification claimed.

**Priority and scope.** Classical all-arcs uniformity differs from the original selected-family formulation. Charatonik and Spyrou, *Depth of dendroids*, Mathematica Pannonica 5/1, p.116, cite Kuperberg (1975), *Uniformly pathwise connected continua*, Theorem 3.5, for failure of the converse with the all-arcs definition. The latter chapter was unavailable, so absolute priority is not asserted. [TBE-OP-1192](https://topologybyexample.com/problems/tbe-op-1192.html) tracks the selected-family formulation.
