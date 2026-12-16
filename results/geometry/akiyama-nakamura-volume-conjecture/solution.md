# The Akiyama–Nakamura Volume Conjecture (2007)

**Theorem.** Among all convex polyhedra folded from regular polygons of area one by perimeter gluing, the unique maximizer up to congruence is the octahedron obtained from the square by Alexander, Dyson, and O’Rourke. Its volume lies between 0.05584679309 and 0.05584679310. Among non-square regular polygons, the maximum is attained by the equilateral triangle and lies between 0.05574488 and 0.05574490.

The conjecture is recorded in [Kano, Ruiz, and Urrutia, *Jin Akiyama: A Friend and His Mathematics*, §3.3 (2007)](https://www.matem.unam.mx/~urrutia/online_papers/Akiyama-Article.pdf#page=20). [Alexander, Dyson, and O’Rourke](https://www.science.smith.edu/~jorourke/Papers/sq.pdf) classified the square gluings and found the candidate octahedron numerically. The related [Open Problems Project Problem 62](https://topp.openproblem.net/p62) allows the starting sheet to be an arbitrary convex shape and is not settled here.

## Proof

Flat realizations have volume zero. For the square, the linked fixed-square proof checks the perimeter-halving and the remaining gluing families, and isolates one maximizer up to square symmetries. Each other row below is an upper bound for **every** Alexandrov folding of the indicated unit-area regular sheet. The case proofs include endpoint gluings and the full continuous ranges, not just finite samples.

| Number of sides | Strict upper bound | Proof |
| --- | --- | --- |
| 3 | 0.05574490 | [Triangle](../equilateral-triangle-max-volume-fold/) |
| 5 | 0.054 | [Pentagon](../regular-pentagon-volume-fold-bound/) |
| 6 | 0.042214 | [Hexagon](../regular-hexagon-max-volume-fold/) |
| 7 | 0.033 | [Heptagon](../regular-heptagon-volume-fold-bound/) |
| 8 | 0.030 | [Octagon](../regular-octagon-volume-fold-bound/) |
| 9 | 0.0222 | [Nonagon](../regular-nonagon-volume-fold-bound/) |
| 10 | 0.040 | [Decagon](../regular-decagon-volume-fold-bound/) |
| 11 | 0.016 | [Hendecagon](../regular-hendecagon-volume-fold-bound/) |
| 12 or more | 0.05573 | [Uniform bound](../regular-polygon-volume-tail/) |

All nine bounds are strictly below the [square’s certified lower bound](../unit-square-max-volume-fold/) of 0.05584679309. Also, every row other than the triangle is below the triangle’s certified lower bound of 0.05574488. The square is therefore the unique maximizing regular sheet, and the triangle is strictly second. The strict gap between the two maxima exceeds 0.00010189.

## Proof collection

The fixed square and triangle notes provide exact one-variable certificates. For side counts 5–11, the separate proofs use exact gluing reductions followed, where necessary, by interval certificates for the realizations or their volumes. At the decagon transition two cap triangulations can differ: a fixed-point argument certifies a common realization throughout a short interval without assuming multiple creases change at exactly the same parameter. The proof for all larger side counts does not enumerate triangulations; it bounds the separation of two corresponding caps and integrates the resulting volume estimate.

The linked case directories contain the mathematical details, executable checkers, and reproduction commands. Numerical reconstructions were used to propose interval boxes; no floating-point sample is used as a proof of coverage or of an inequality.
