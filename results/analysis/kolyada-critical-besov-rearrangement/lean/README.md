# Lean formalization of Note 1110

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Core, Step, Norm, Atomic, Geometric, Stair, Function, Regularity, Levels, Rearrange, Kink, Statement, NormAudit, Equimeasurable, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

Classical equimeasurability of decreasing rearrangement was previously formalized independently by Google DeepMind PaperLib in [Equimeasurable.lean, theorem `equimeasurable_decreasingRearrangement`](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/MeasureTheory/Function/Equimeasurable.lean#L201) (4 December 2026). Its general measure-theoretic result is an antecedent of the elementary equimeasurability argument, not the Besov endpoint counterexample. Tau Ceti also has [decreasing rearrangement of sequences with equicardinal strict superlevels](https://github.com/TauCetiProject/TauCeti/blob/2206d405e2f22a5b16fc2aa037214b235e73f473/TauCeti/Topology/Order/DecreasingRearrangement/Basic.lean#L216) (December 2026), a different discrete model. Our development uses Mathlib for the underlying analysis and measure theory; it does not import these external files. No claim of first formalization of such classical ingredients.
