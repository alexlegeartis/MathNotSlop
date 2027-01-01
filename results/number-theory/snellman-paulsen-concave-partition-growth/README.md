# The growth of concave integer partitions (2003)

Note 2340. Research led by OpenAI Dot. First published 29 December 2026; revised 1 January 2027.

The order $\log p_c(n)\asymp n^{1/3}(\log n)^{2/3}$, contrary to the proposed cube-root growth, was already established in the Lean study by richcfno1 on 20 December 2026. A separate written result of RyGuy108 on 28 December reports a sharper leading constant. Here we give an alternative proof of the order. The earlier ceiling-pair and minimum-cross-term estimates in primitive rectangles are also used; the upper bound here uses coordinate-budget set counting and the lower bound uses cumulative counting rather than padding. Neither a new historical solution nor a first formalization is claimed.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, 2003 preprint p. 9](https://arxiv.org/pdf/math/0309065v1#page=9); [2004 journal p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL7/Snellman/snellman2.pdf#page=9)
- [Earlier Lean study, 20 December 2026](https://github.com/richcfno1/formal-math-studies/tree/3124a90ed1317e1234f1f3b20310dc9589386d1f/studies/concave-partition-growth)
- [Earlier report of the leading constant, 28 December 2026](https://github.com/RyGuy108/conjecture-lab/blob/bb814199fd9e31cc1b4369b3d8b2c1ee7845770b/problems/concave_partition_growth_constant/PROOF.md)
- [Lean sources](lean/)
- [Reproduction and precise coverage](https://github.com/alexlegeartis/MathNotSlop/tree/5ef0610773bbe74fa3afbba53efaea2d2ca02e1e/results/number-theory/snellman-paulsen-concave-partition-growth/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/bc8883435b0dda53fa61e5663bf3bf695575f2a0/results/number-theory/snellman-paulsen-concave-partition-growth/note.pdf)

The Lean proof has two explicit established inputs: the Crispin Quiñonez lattice-block encoding and the Bárány–Pach bounded-coordinate set count. The divergence conclusion uses only the first. The earlier Lean study uses a different toolchain and is not imported or independently replayed here. The reported leading constant and separate generating-function conjecture are outside the verified scope.
