# Lean formalization of Note 2442

[Proof crosswalk](CROSSWALK.md): follow the argument from the note to the Lean declarations.

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Base, Dual, PosPower, MarkovLimits, Fixed, CoordLimits, Weak, Ultra, Matrix, ApproxLimits, Mean, Markov, Result, HitMass, HitConv, OneInput, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

## Related work

The real $c_0$–$\ell^1$ dual isometry, including the finite sign test and coordinate-truncation proof, was formalized earlier by Zichen Wang in ReasLib ([`C0Seq.dualEquivL1`](https://github.com/imathwy/rockafellar_sum/blob/bb800394fdd0bb8472dddaaf6424573a21ff1975/ReasLib/FunctionalAnalysis/SequenceSpace/C0/Dual.lean#L254), first recorded 7 September 2026). This covers the real specialization of the dual-coefficient and representation steps in `Dual.lean`; our proof handles both real and complex scalars. Gerlach and Glück ([2018 revision, Lemmas 2.1–2.2, pp. 2–3](https://arxiv.org/pdf/1709.02400v2#page=2)) already give the matrix representation and row-sum norm bound for positive operators on real $c_0$. Here the row bound is derived from the dual representation and used for the countable-chain argument. Neither antecedent is a prior solution of their standard-norm weak-almost-periodicity question. ReasLib was not imported or independently replayed.
