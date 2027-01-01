# Lean formalization of Note 2340

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Base, Mass, Partition, Dyad, BandHolder, Bands, UpperScale, Upper, RowBound, LowerScale, PrimitiveBase, PrimitiveCount, LowerBlocks, Lower, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

This is an alternative formalization. The [earlier study by richcfno1](https://github.com/richcfno1/formal-math-studies/tree/3124a90ed1317e1234f1f3b20310dc9589386d1f/studies/concave-partition-growth) already gives the order of growth and a Lean proof. The two arguments share the ceiling estimate and minimum cross terms. Here the upper bound uses a bounded-coordinate set theorem and the lower bound uses cumulative counting. The [leading constant reported by RyGuy108](https://github.com/RyGuy108/conjecture-lab/blob/bb814199fd9e31cc1b4369b3d8b2c1ee7845770b/problems/concave_partition_growth_constant/PROOF.md) is not verified by this code.
