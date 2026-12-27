# Maximum Volume by Perimeter Halving (2002)

An explicit centrally symmetric hexagon improves the lower bound to **0.07004898979**. Its perimeter-halving fold has twelve triangular faces. The maximum exists, lies below 0.08820, and is not identified.

A unit-area rectangle of aspect ratio 12:5 folds by perimeter halving into a convex octahedron of volume greater than 0.06674101, more than 19% above the square's maximum. The square is therefore not optimal among arbitrary convex sheets. For [TOPP Problem 62](https://topp.openproblem.net/p62), we also prove that the maximum is attained and is less than 0.08820. The maximizing sheet is not known.

- [Certified optimization to arbitrary accuracy (PDF)](certified-optimization.pdf), with [proof](certified-optimization.md). The same note proves algebraicity for each fixed number of source corners.
- [Exact hexagonal construction (PDF)](hexagon-witness.pdf), with [proof](hexagon-witness.md) and [exact JavaScript verifier](verify_beveled_hexagon_strong.js)
- [Upper bound and attainment (PDF)](analytic-bound.pdf), with [upper bound](normal-cone-upper-bound.md) and [attainment proof](attainment.md)
- [Exact rectangle construction (PDF)](note.pdf)
- [Proof and constructions](solution.md)
- [Exact Python certificate](verify_rectangle.py), no third-party dependencies

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot with GPT-6.3 Astra (Max). Part of [SLOP](https://mathnotslop.github.io/).

[Supplementary reproducibility details](reproduction.md).

The hexagonal certificate is reproduced with `node verify_beveled_hexagon_strong.js`. Its signed BigInt intervals use denominator 2^104; the candidate center, approximate inverse, and radius-2^-26 coordinate box are checked by exact contraction and support inequalities, not trusted as numerical results.
