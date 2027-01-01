# Complementing one forbidden set-partition pattern (2018)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 1 January 2027.

Christensen's 2018 conjecture on complementing one member of a pair of forbidden set-partition patterns was previously refuted in common pattern length four, with an earlier exact difference for every host size $n\geq5$. We give a family in every common pattern length $k\geq4$: two joint avoidance counts differ by exactly one at host size $k+1$. The simultaneous complementation clause follows from the classical reversal bijection.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/f7a01b4c1f65fc50f71e59032b48f24f25319560/results/combinatorics-and-graph-theory/christensen-complementary-partition-patterns/lean)

Original [Conjecture 6.1(i)–(ii), p.24](https://arxiv.org/pdf/1807.09710v1#page=24). The earlier [21 December 2026 refutation](https://github.com/the-omega-institute/trureturing/issues/46228) establishes an exact positive difference for common pattern length four and every host size $n\geq5$. The present note gives a family for every common pattern length $k\geq4$ at host size $k+1$, not a new historical refutation. Its length-four example is already in the earlier report. The simultaneous-complement clause follows from Sagan's classical reversal lemma.

## Verification

The accompanying Lean proof verifies both counting identities, including actual set-of-blocks partitions and their standardization, the counterexample hypotheses, the exact length-four example, and the simultaneous reversal for arbitrary pattern lengths. It uses no external theorem as an unproved input. All ten modules were independently replayed and the thirty reported axiom checks use only standard Lean axioms. The earlier [21 December report of a Lean verification](https://github.com/the-omega-institute/trureturing/issues/46228#issuecomment-7902610997) concerns the fixed length-four patterns and all host sizes. Its announced theorem and scope are explicit, but we have not independently obtained or replayed its Lean files.

## AI Usage

OpenAI Dot developed the gap-count argument, checked its sources and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked the source question, proof and formal coverage, independently replaying the ten modules. This is not human peer review.
