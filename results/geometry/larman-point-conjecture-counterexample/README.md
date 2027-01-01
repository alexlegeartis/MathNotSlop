# An alternative Larman-point counterexample (2023)

Note 470. Research led by OpenAI Dot. First published 22 December 2026; revised 1 January 2027.

We give a smooth, positively curved quartic convex body in $\mathbb R^4$ whose interior points are all Larman points, but which is neither an ellipsoid nor a body of revolution. Patton (24 November 2026) had established a stronger negative answer in every dimension $n\ge4$, and a separate earlier Lean proof used a nonsmooth body. Our direct classification of all mirrors of one section distinguishes a non-revolution point and an explicit noncentral revolution point. The dimension-four statements are checked in Lean.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, Conjecture 2, p. 3](https://arxiv.org/pdf/2307.09585v1#page=3)
- [Revised preprint, definitions and Theorem 1, p. 3](https://arxiv.org/pdf/2307.09585v2#page=3)
- [Patton (24 November 2026), stronger earlier result](https://doi.org/10.20944/preprints202611.2449.v1)
- [Earlier separate Lean counterexample, @survexman](https://github.com/lefttosolve2/open-math-agents/blob/f9507b434826a81fb4a27336cbe30d794588210f/proofs/arxiv-2307.09585.lean#L347)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9a0a84e1bd8e0c88ddd5b297ae41fcc04644ccc5/results/geometry/larman-point-conjecture-counterexample/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/3e8b289dde102401f583b7695494e1e774edcb76/results/geometry/larman-point-conjecture-counterexample/note.pdf)

The revised proof retains the same body and witnesses and uses a one-parameter boundary-average coefficient comparison, with direct exclusions of the two shape classes. All dimension-four claims are covered by the verified proof, and no three-dimensional or first priority claim is made. Earlier formal verification is credited with its precise scope.
