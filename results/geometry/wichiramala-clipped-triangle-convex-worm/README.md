# A robust three-segment counterexample to Wichiramala's clipped-triangle conjecture (2005)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 25 December 2026; revised 1 January 2027.

A single symmetric three-segment convex arc of length one excludes every placement into Wichiramala's asymmetric clipped triangle (2005), even when its first cut height varies by up to $10^{-4}$ from the printed $0.438925$. In particular, it excludes the natural exact-height interpretation using the breadth of the unit broadworm. The literal rounded height already fails by the classical broadworm width bound. Our proof gives a strict uniform obstruction independent of that rounding issue, using translation elimination and eleven rational angular intervals.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/83d409758d2cde3bbfa622444500b2a744c20039/results/geometry/wichiramala-clipped-triangle-convex-worm/lean)

The [source conjecture and figure](https://elibrary.tsri.or.th/fullP/MRG4780036/MRG4780036_full.pdf#page=15) have a rounded first cut height of 0.438925, the value provided for the unit broadworm breadth. The literal decimal case follows from the earlier classical breadth bound; our exact uniform certificate excludes every first height within $10^{-4}$ of that decimal, including the actual breadth $b_0$. No other cover or general minimum-area result is claimed.

## Verification

The exact Euclidean metric, convex hull and metric variation of the arc, both orientations of arbitrary Euclidean isometries, translation criterion, eleven rational concave interval checks and the entire first-height perturbation theorem are formalized in Lean, without external mathematical premises. The area formula is checked as an elementary determinant calculation of two triangle areas, not a separately formalized planar Lebesgue area theorem. The classical broadworm comparison above is separate from the checked counterexample. Thirteen modules were independently replayed and the nineteen reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the counterexample, the revised exact interval certificate and its formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and formal coverage, independently replaying the thirteen modules. This is not human peer review.

## Revision history

The revision replaces the grid and Lipschitz estimate with eleven exact rational interval checks, proves rounding robustness, records the classical breadth obstruction to the literal decimal case, and adds verification. The results of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/wichiramala-clipped-triangle-convex-worm/note.pdf) are preserved, with the stronger exact-height scope stated explicitly.

[Independent rational check of the classical broadworm width](broadworm-width-check.py) (Python 3, separate from Lean). The earlier [grid check](check.py) applies to the original decimal height.
