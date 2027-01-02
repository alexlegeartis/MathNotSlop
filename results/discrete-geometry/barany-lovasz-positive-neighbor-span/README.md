# Positive neighbor equations can have unbounded rank for convex polyhedra (1982)

Note 1506. First published 25 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that, in each fixed dimension at least three, centrally symmetric convex polytopes admit positive neighbor equations with arbitrarily large span, even for antipodal unit labels and reversible coefficients. This refutes the first conjecture of Bárány and Lovász (1982). The conjectured dimension bound holds in dimensions one and two.

- [Original first question, p. 325](https://www.renyi.hu/~barany/cikkek/10.pdf#page=3)
- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/bfbf3b063edff0ad4e3fd49e0446425eb317c95c/results/discrete-geometry/barany-lovasz-positive-neighbor-span/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/discrete-geometry/barany-lovasz-positive-neighbor-span/note.pdf)

Grade B. The Lean formalization verifies the explicit finite-coordinate three-dimensional convex hull, full affine dimension, singleton exposure, exact edge graph and central symmetry; the positive neighbor equations, antipodal unit labels, reversible coefficients and full rank; the higher-dimensional product and its actual affine span and edge graph; and the rank-four prism and low-dimensional bounds. Two established geometric results are explicit theorem parameters, not additional axioms: the generic face and duality facts for full-dimensional finite convex hulls (Matoušek, 2003, §5.3, pp. 55–59) and additive dimension and face structure of Cartesian products (Ziegler, Example 2.7, p. 648, with Matoušek, p. 57, for cube faces). The explicit geometric constructions satisfy the generic premises. The regular prism is identified with the standard polygon–segment product; its exact trigonometric label table and rank are verified, not a separate formal regular-polygon construction. All 25 accepted modules were independently replayed successfully; all 40 named theorem audits used only standard Lean axioms.

## AI Usage

OpenAI Dot developed the cap construction, label and weight equations, and Lean formalization.

## AI Reviewers

A separate OpenAI Dot review checked the original question, mathematical proof, established inputs, formal scope and independently replayed the accepted Lean sources.
