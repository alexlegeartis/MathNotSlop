# Three center conjectures for equifacetal simplices (2004, 2009)

Note 1279. Alexey Kravatskiy. Research led by OpenAI Dot. First published 24 December 2026; revised 2 January 2027.

The [2004 preprint, Conjecture 1](https://arxiv.org/pdf/math/0408132v1#page=5) and [Edmonds' 2009 paper, Versions 1–2 (p.567) and Version 3 (p.569)](https://doi.org/10.1515/ADVGEOM.2009.027) ask about continuous centers of equifacetal simplices. Versions 1 and 2 hold in every dimension: finite polynomial tests of rooted vertex permutations give one finite continuous family, and interpolation realizes every symmetry-fixed point of the affine span. The constructed formulas are continuous even on degenerate tuples. The singleton case is immediate on paper.

Version 3 is false: every non-vertex-transitive walk-regular simple graph with at least three vertices gives a simplex with identical incident edge-length multisets, with centroid, incenter, circumcenter and all perimeter power centers coincident, but not equifacetal. The [known 12-vertex walk-regular graph listed by Mark Farrell](https://markfarrell.github.io/2016/12/17/examples-of-walk-regular-graphs.html), graph6 KCOfeqkfJkLg, gives a counterexample in dimension eleven. The prior graph, Edmonds' original symmetry and low-dimensional results, Devidé's characterization via Edmonds, and the earlier noncontinuous center framework of [Prieto-Martínez](https://arxiv.org/abs/2301.09945v2) are credited. The broader 2025 questions on arbitrary geometric-object spaces and the stronger single-center demand are distinct. No smallest dimension or firstness claim.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib) · [Citation](CITATION.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3c033dff139b35adfe32296f75ea683a328781b4/results/convex-geometry-and-geometric-probability/edmonds-equifacetal-simplex-centers/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/edmonds-equifacetal-simplex-centers/note.pdf) · [First repository PDF](https://github.com/alexlegeartis/MathNotSlop/blob/c19786880bc0a02b787e16627121827a5dced9a1/results/convex-geometry-and-geometric-probability/edmonds-equifacetal-simplex-centers/note.pdf)

**Grade A, modified route.** All 24 accepted exact modules independently replayed and 198 distinct named axiom checks contain standard axioms only or none. The actual metric isometry, finite orbit separation, fixed-point characterization, global continuity, positive definite Gram realization, geometric incenter and circumcenter, literal multiset and all natural perimeter power centers, and exact eleven-dimensional example are verified. No additional mathematical premises. All previous scientific conclusions retained. No firstness inferred from the bounded prior-formalization screen.

**AI Usage:** OpenAI Dot developed and revised the proof and formalization, checked sources and the graph certificate.

**AI Reviewers:** A separate OpenAI Dot review reconstructed the proof, checked source and prior scope, independently calculated the graph certificate and replayed all 24 accepted modules. This is AI review.
