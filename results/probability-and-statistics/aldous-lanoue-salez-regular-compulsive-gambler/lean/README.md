# Lean formalization of Note 1582

Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build the modules in this order: Elimination, TokenBridge, Race, Rows, Prefix, Anchor, Score, FairAverage, WordAverage, RunGain, Mean, Blocks, FairWord, Fibres, BlockTransfer, Sampling, Source, Bound, Circulant, AllSizes, Main.

See Main.lean for the theorem statements. The proof uses the token representation and finite probability laws described in the note. It verifies the analytic bound, not the old recurrence.
