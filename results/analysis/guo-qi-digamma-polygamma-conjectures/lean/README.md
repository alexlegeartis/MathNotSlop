# Lean formalization of Note 1161

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Series, HSeries, Short, Kernel, IntegralModel, Poly, HNeg, HPos, Limits, Actual, ActualLimits, ActualMono, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The classical ingredients are independently documented: [Mathlib's hasSum_zeta_two](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/ZetaValues.lean#L452) reindexes the Basel sum (the n=0 term is totalized to zero). The [LiDigamma real series theorem](https://researchai.dev/lean/LiDigamma/) (psiReal_eq_DinfR, source lines 256–257, site reports Aug22 2026 update) proves the t>0 part of the digamma formula, whereas [ATLAS's Real.hasSum_digamma_series](https://github.com/Deicyde/atlas-lean/blob/1e3f5c13cb034cbe231d3de576b3d03bf773d9d4/MathlibExt/Analysis/SpecialFunctions/Gamma/Digamma.lean#L398), first observed file commit 5 October 2026, has x>0 and argument x+1, hence t>1. Neither of these real series results gives the entire domain (-1,∞) off zero. [Anthropic Zeta23](https://github.com/anthropics/zeta-23-lean/blob/cac1c55684ee31ed76a4c0573e974c01794851c5/Zeta23/GammaFacts/Series.lean#L492), first-file commit 7 August 2026 02:17:33Z, proves digamma_series for Complex.digamma and z in Complex.integerComplement (off all integers); it therefore includes negative nonintegers as well as positive nonintegers. This is the complex formula, not the real quotient bridge (not shown by this file). None of these ingredient results proves the two composite conjectures. These earlier proofs have not been independently replayed or imported to discharge the named premises. No firstness claim.
