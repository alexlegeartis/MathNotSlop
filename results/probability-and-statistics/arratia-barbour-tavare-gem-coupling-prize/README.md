# A Better Coupling of Age-Ordered Cycles and GEM (2006)

**Status:** Refutation. **Significance:** ★4.

Arratia, Barbour and Tavaré's [historical $100 conjecture](https://user.math.uzh.ch/barbour/pub/Barbour/ABT_ThreeCouplings.pdf#page=4) asserted that their common-uniform coupling of age-ordered random permutation cycle lengths with GEM gives the best logarithmic expected ℓ₁ cost.

A two-step equal-probability exchange of intermediate integer residuals preserves the exact two marginal sequence laws and strictly lowers the expected ℓ₁ cost by at least δ log n, for some absolute δ>0. The authors' cost asymptotic then disproves the proposed lower bound. No claim is made about the exact optimum or the ranked Poisson–Dirichlet coupling. Exact original wording is from the indexed author preprint; final visual text was unavailable.

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale. [Overview](https://mathnotslop.github.io/overview/) and [citation](CITATION.bib).

## Formal verification

The complete refutation, including a direct proof of the natural-cost limit, is formalized in Lean 4.29.0. See [ABT.lean](lean/ABT.lean) and the [proof-to-Lean crosswalk and reproduction commands](lean/README.md). The final theorem `ABT.refutation` depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

**AI credit:** OpenAI Dot developed the coupling exchange and mathematical argument; OpenAI Codex (Astra 6.3 Max) developed and verified the complete Lean formalization, including alternative frequency and natural-limit proofs.
