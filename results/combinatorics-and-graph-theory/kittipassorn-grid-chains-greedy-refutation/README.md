# The greedy column order fails for maximal chains in a square grid

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

[Kittipassorn's conjecture as printed in Luo (2021, Conjecture 2.6, p. 37)](https://hlma.hanglung.com/getattachment/a0abb8c2-4b3b-4c05-b47c-cebc5b532172/11-silver.pdf#page=5) proposed a greedy column order for maximizing the number of maximal chains in a fixed-size subset of a square grid. A 38-point set on the 7-by-7 grid improves its count from 806 to 808. In every band of half-width at least three, a consecutive partial next column is best placed centrally; beginning at its bottom is strictly worse whenever at least two sites remain unfilled.

The conjecture is attributed to an unpublished 2014 manuscript. This is a full refutation, not a solution to the broader [Johnson–Leader–Russell Question 9](https://arxiv.org/pdf/1309.4643#page=5). The prior fixed-layer compression and small-size exact results are not contradicted.

[Proof](proof.md)

**AI credit.** OpenAI Dot found the strict greedy counterexample and checked the chain-count argument; independent AI review passed. The declaration and review scope appear in the note.
