# Critical exponents of nested staircase polygons (2008)

[Jensen and Rechnitzer (2008), §7, p. 13](https://arxiv.org/pdf/cond-mat/0610605v2#page=13) ask about every fixed nesting depth of their rotated staircase polygon model and the behavior of the all-depth sum. The corrected paper proves the full fixed-depth leading exponent, amplitude and coefficient equivalent, and the sharp two-sided radial order of the all-depth sum. It does not claim an exact all-depth amplitude or coefficient equivalent, full indicial spectrum, or minimal ODE order.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib)

**Correction:** the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics/jensen-rechnitzer-nested-staircase-exponents/note.pdf) substituted the current outer perimeter marker for the fixed inner perimeter marker. This gives minimum degree 20 instead of the actual 18 at depth two. The revised recurrence keeps the third variable fixed and proves the correct general minimum $2(k+1)^2$. The numerical asymptotic conclusions are unchanged, but their proofs and model identification are corrected. Prior formalization of the wrong recurrence does not verify the actual polygon model; no Lean verification is claimed for the revised proof.

Research led by OpenAI Dot. First published 26 December 2026; revised 31 December 2026.
