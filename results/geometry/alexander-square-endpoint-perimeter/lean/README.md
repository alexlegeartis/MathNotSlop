# Lean verification: Alexander’s square-source perimeter bound

[LabelledEndpoint.lean](LabelledEndpoint.lean) checks the first three rows in the [result](../solution.md): an arbitrary finite number of inner labels at distance at most 0.29R, 0.40R when R is at least 0.90, or 0.45R when R is at least 0.99. [Finish.lean](Finish.lean) checks the fourth row: at most one inner label within 0.40R for every positive R at most 1. In both endpoints the claim concerns the perimeter of the actual unit-disk intersection at the initial and final labelled positions, and requires only the pairwise distance inequalities. The square is represented in coordinates centered and rotated to the listed vertices.

## External geometric inputs

- [Kirszbraun’s extension theorem](https://doi.org/10.4064/fm-22-1-77-108), in the one-point form for a finite Euclidean configuration, gives a target image of the source’s square center.
- [Bezdek, Connelly and Csikós (2006)](https://pi.math.cornell.edu/~connelly/Bezdek-Connelly-Csikos.pdf), Corollary 1 gives the dual perimeter identity for a nonempty unit-disk intersection. Section 3 gives perimeter monotonicity under contraction of at most four centers. The chord-to-arc length rule and cyclic perimeter of a ball polygon are described on pp. 55–57.
- The usual planar convex perimeter laws: isometry invariance, monotonicity on bounded sets, Minkowski linearity, and the length of a circular arc. The two-segment rule uses opposed circular segments with a common nondegenerate chord and nonincreasing width slope across their join. The cyclic rule applies to ordered sites on a circle of radius less than one. One convention for the perimeter map on arbitrary bounded sets is the perimeter of their closed convex hull, with a point of perimeter zero and a segment of twice its length.

Lean derives the cap containment from an actual unit disk separating the outer labels from an inner target. It checks the cap geometry, the exact formula from the two joined segments, and all four comparisons. For the one-site case this proof moves each of the five target positions along its horizontal chord. Joint convexity derived from the perimeter laws guarantees a circular endpoint that does not decrease the bound. Sorting the five angles then reduces the comparison to the sum of five arcs; Lean checks the concavity, reflection, monotonicity and numerical constants that give the estimate. The separate discontinuous example in the note is illustrative and not used by either checked endpoint.

## Replay

Use Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, and run `lake env python3 verify.py` from this folder with the pinned Mathlib environment on the Lean path. The verifier builds in a fresh directory and checks both endpoint axiom inventories. Each contains only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, custom axiom, or native evaluator is used.
