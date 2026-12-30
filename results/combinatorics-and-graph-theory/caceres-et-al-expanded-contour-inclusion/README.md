# A counterexample to the expanded-contour inclusion (2005)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Cáceres, Puertas, Hernando, Mora, Pelayo and Seara (2005)](https://web.mat.upc.edu/ignacio.m.pelayo/research/ENDM05.pdf#page=5), p. 29, after Proposition 3.3, ask whether every eccentric vertex of a contour vertex lies in the geodetic closure of the contour. The equivalent expanded-contour inclusion is repeated in [Cáceres et al. (2006), Section 3.1](https://doi.org/10.1016/j.disc.2005.12.012) and in [Brešar, Kovše and Tepeh (2011), p. 212](https://doi.org/10.1007/978-0-8176-4789-6_8).

## Result and scope

A connected graph on thirteen vertices has an eccentric vertex of one of its contour vertices that lies on no geodesic joining two contour vertices. This disproves the expanded-contour inclusion asked by Cáceres et al. in 2005 and repeated in 2006. An explicit distance matrix certifies the counterexample. In this graph the second geodetic closure of the contour is still the entire vertex set.

The result answers one linked historical yes/no question. It neither refutes the universal two-iteration assertion nor establishes a smallest counterexample. The earlier graph families and distinct computational results are credited in the proof.

- [Full proof and finite certificate](proof.md)
- [PDF note](note.pdf)
- [Bibliography](refs.bib)
- [Citation](CITATION.bib)

## AI Usage

OpenAI Dot found the explicit graph, developed its distance certificate, checked the historical question and related literature, and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher recomputed the distances and the contour and eccentricity sets using a separate breadth-first search, verified the hand-checkable certificate, and checked the original formulation and related literature. No formalization or human review is claimed.
