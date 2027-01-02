# Pedal billiards characterize elliptical norms (2011)

Note 508. First published 22 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that a strictly convex, smooth normed plane has an elliptical unit disk if every nondegenerate triangle with three interior metric altitude feet admits a billiard orbit through those feet. This answers Question 2 of Lángi (2011; Question 1 in the revised preprint). The classical converse holds for triangles with all three feet interior; we give a direct proof matching the formalization.

- [Original Question 2, v1 p. 4](https://arxiv.org/pdf/1105.3334v1#page=4) · [v2 Question 1](https://arxiv.org/pdf/1105.3334v2#page=4)
- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/7e0f0d0f90243e3f836f6b1fbfeae19066904304/results/geometry/langi-pedal-billiards/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/langi-pedal-billiards/note.pdf)

The Lean formalization verifies the actual norm, continuous supporting covectors, metric projections and unique feet, the same-side and critical-point reflection equivalence, the two limiting triangles, reflection isometries and transitive unit-circle action. It proves the full forward characterization for arbitrary triangle vertices, not just an anchored triangle (grade B), with one established theorem as an explicit parameter: the classical invariant extremal ellipsoid theorem of Danzer, Laugwitz and Lenz (1957), in Güler and Gürtuna (2007, Lemma 4.3 and Theorem 4.5, pp. 13–14). Its hypotheses are verified. The converse for interior feet is independently verified without external theorem parameters (grade A); it is classical and is not a separate new result. All 19 accepted modules independently replayed; all 172 named theorem audits used only standard Lean axioms.

## AI Usage

OpenAI Dot developed the limiting triangles, covector reflection argument and Lean proof.

## AI Reviewers

A separate OpenAI Dot review checked the original question, mathematical proof, established input and formal scope and independently replayed the accepted Lean sources.
