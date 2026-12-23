Part of [SLOP: Small and Large Open Problems](https://mathnotslop.github.io/).

# Exact Folding to a Given Polyhedron (2020)

Alexey Kravatskiy.

Research led by OpenAI Dot.

**Original question.** Given a polygon and a polyhedron with equal surface areas, [Ryuhei Uehara, Open Problem 4.1.1, p. 59](https://doi.org/10.1007/978-981-15-4470-5_4) asks to “determine whether \(Q\) can be folded from \(P\) or not.” This is static folding and gluing with no overlap or gaps.

**Answer.** A finite exact test applies also to nonconvex targets. A small fixed mesh of the source puts each triangle inside a single target vertex star. Developing its angular cover bounds the number of required pieces, so exact triangle isometries, coverage and continuity can all be tested by real quantifier elimination. The algorithm is effective for algebraic input. It does not impose a crease pattern, guarantee a continuous rigid motion, solve the unknown common-net problem, or claim an efficient running time.

## Related Work

The [box algorithm](https://doi.org/10.7155/jgaa.00520) and [stamping algorithms](https://doi.org/10.1007/s00454-022-00415-7) are faster exact methods for special targets. [Kamata's 2023 thesis](https://hdl.handle.net/10119/18417), Lemma 10, bounds boundary-edge crossings for commensurate targets. The present bound is for whole source triangles and imposes no commensurability assumption. [Kane, Price and Demaine](https://erikdemaine.org/papers/Alexandrov_WADS2009/) approximate the embedding of a supplied metric, not the exact fixed-target equality over alternative gluings.

[Proof PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib) · [Citation](CITATION.bib)

## AI Usage

OpenAI Dot developed the bounded mesh and angular-development proof, specified the finite decision test, verified sources, and drafted the note.

## AI Reviewers

An independent OpenAI reviewer checked the local nonoverlap, angular lift and counting argument, and exact feasibility conditions.

[Proof](proof.md)
