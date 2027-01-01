# Corner-peelable classes without minimum-degree corner peelings (2012)

Note 2434. Research led by OpenAI Dot. First published 30 December 2026; revised 1 January 2027.

A nonempty open convex region realizes an ample class of VC dimension three, with 17 concepts on eight coordinates, which admits a corner peeling but no peeling in which every deleted corner has minimum degree in the remaining class. This negatively answers the literal general-class conditional after Example 13 on p. 1238 of Rubinstein and Rubinstein (2012), identified there with Question 50. It does not answer the maximum-class-only restriction or refute sample compression schemes in general.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Source question, p. 1238](https://www.jmlr.org/papers/volume13/rubinstein12a/rubinstein12a.pdf#page=18)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3a42ca6407cfcbbc51784d68977d5d57abf7ce1b/results/combinatorics/rubinstein-rubinstein-minimum-degree-corner-peeling/lean)
- [Bibliography](refs.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/5841adb5b8f88c8bc2f7be7cd77c96ebc6794bc5/results/combinatorics/rubinstein-rubinstein-minimum-degree-corner-peeling/note.pdf)

The revised proof retains the same construction, using an explicit equivalent corner criterion and a finite deletion certificate. All six exact Lean modules were independently replayed. The complete stated claim follows without additional mathematical inputs; finite checks use the Lean kernel, not native evaluation. The related work distinguishes earlier examples with no possible corner peeling from failure of simultaneous minimum-degree and corner peeling even when a corner peeling exists. No new claim is made about maximum classes or the general compression conjecture.

Guan’s related theorem already establishes proper unlabeled compression for nonempty ample classes of VC dimension at most three, without requiring such a deletion order ([paper](https://arxiv.org/abs/2612.41877v1), [Lean](https://github.com/keverage-guan/ample3/blob/4343b0a6e260a2e0e151ad60ad7cd3d8e4e651fd/lean/Ample3/Main.lean#L131)). It does not assert or require simultaneous corner and minimum-degree peeling; its code is not imported here.
