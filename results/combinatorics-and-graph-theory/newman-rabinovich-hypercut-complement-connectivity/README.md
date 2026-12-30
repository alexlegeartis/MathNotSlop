# Bounded facet connectivity in complements of hypercuts (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Newman and Rabinovich (2015), p. 8 after Corollary 4.3](https://arxiv.org/pdf/1502.02232v1#page=8) asked whether the lower bound of $d-1$ on the vertex connectivity of a hypercut's complementary facet graph can be substantially strengthened for $d\geq2$. Their [2018 manuscript, p. 7 after Corollary 4.8](https://cs.haifa.ac.il/~ilan/online-papers/connectivity_facet_graph.pdf#page=7) suggests dependence on the number of vertices. The [journal article](https://doi.org/10.1007/s11856-019-1923-1) appeared in 2019.

## Result and scope

Complements of simplicial hypercuts need not become highly connected as the number of vertices grows. For every $d\geq2$ and $n\geq d+4$, we construct a $d$-hypercut over any field of characteristic different from two whose complementary facet graph has vertex connectivity at most $2d-2$ for even $d$ and $2d$ for odd $d$. The construction glues simple two-cycles, takes their signed complements, and duplicates vertices without increasing the degree of a prescribed facet. We also prove a sharp field-independent lower bound of two for the connectivity in dimension two when $n\geq5$, attained over the rationals. These results constrain the strengthening proposed by Newman and Rabinovich: in any fixed dimension a universal lower bound cannot grow without bound in $n$.

The construction is unconditional. Earlier [Linial–Newman–Peled–Rabinovich (2014/2019), Theorem 3.1](https://arxiv.org/pdf/1408.0602v3#page=4) provides rational examples of degree at most six at admissible primes. Applying the new duplication lemma to a single such example already extends that bound in dimension two. The present construction gives the sharp field-independent bound of two, attained over the rationals, and extends the uniform upper bounds to every fixed dimension. The characteristic-two lower bound is already implied by the original paper's theorem on 2-cocycle supports. No matching upper bound over characteristic two for all larger orders, or optimal higher-dimensional connectivity, is claimed. The result obstructs unbounded growth in vertex count, not every bounded improvement depending on $n$.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the construction, examined the literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, original question and related literature within the stated scope. No formalization or human review is claimed.
