# Finite marked polytope reconstruction and ridge rigidity (2023)

Note 1704. Alternative proof of finiteness of convex realizations of a specified labelled edge graph, edge lengths and vertex-mark distances, for arbitrary mark and dimension. A Lean formalization also verifies uniqueness with the face lattice and mark in the relative interior of a face of intrinsic codimension at most two, with no restriction on the other mark.

Both of Martin Winter's [Questions 5.12 and 5.13](https://arxiv.org/pdf/2302.14194v1#page=25) were previously answered by Blake Stone: [finiteness](https://github.com/blakestone-x/math/blob/47c53dff71e4eb713586a46759f47fc1f670208d/Geometry/Winter-Finite-Pointed-Polytope-Reconstruction-20261224/paper.tex) first commit 24 December 2026 21:07:21 UTC and [ridge uniqueness](https://github.com/blakestone-x/math/blob/2377064fc5d1bb4b9a38663d6d3db38868698af7/Geometry/Winter-Ridge-Origin-Unique-Polytope-Reconstruction-20261224/paper.tex) 21:13:03 UTC. Stone's signed angular closure proof is the mechanism also used by the first version of this note; the revised finiteness proof uses the cycle form of Sabitov's volume theorem and integrality. Finiteness also follows from [Connelly (1978)](https://doi.org/10.4310/jdg/1214434607) and the standard semialgebraic path and polytope face-lattice arguments. The negative-bisector order comparison is the same main mechanism used by Stone. We do not claim firstness for either question.

- [PDF](note.pdf)
- [Proof](proof.md)
- [Bibliography](refs.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/winter-marked-polytope-reconstruction/note.pdf)
- [Lean verification and reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/7d3d0a75222ba41de1dc64033140cfb5d8aa83c0/results/geometry/winter-marked-polytope-reconstruction/lean)

First published 26 December 2026; revised 1 January 2027. Grade B: actual statements checked from four explicit established inputs for finiteness and nine for ridge uniqueness. No new historical solution count.
