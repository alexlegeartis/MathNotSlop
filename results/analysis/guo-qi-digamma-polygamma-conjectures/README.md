# Two conjectures on the digamma and polygamma functions (2009)

Note 1161. First published 24 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

We prove both conjectures of Qi and Guo (2009 preprint) / Guo and Qi (2010 journal): strict concavity and convexity on the respective intervals, and strict parity-dependent monotonicity of the square-root combinations with every stated endpoint limit. The square-root substitution and derivative reduction were already given in the original article, and the scaled polygamma monotonicity is classical (Alzer; Cao–Niu–Qi; Qi–Guo–Guo). We do not claim firstness or the broader six-parameter conjecture.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Original Remarks 3–4, p. 3, 2009 preprint](https://arxiv.org/pdf/0903.1003v1#page=3) · [Journal Remarks 1.9 and 1.11, p. 222](https://dergipark.org.tr/tr/download/article-file/86737#page=4)
- [Lean sources](lean/) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/224ca4871f8d832a705245e785a75a815c923725/results/analysis/guo-qi-digamma-polygamma-conjectures/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/1765a58115b6647c3dbfca22f0c1840995a2ffd1/results/analysis/guo-qi-digamma-polygamma-conjectures/note.pdf)

The Lean proof verifies both questions using actual real Gamma derivatives and five explicit established formula inputs, detailed in Reproduction, rather than assuming any composite sign, monotonicity, or endpoint assertion. Earlier generic formalizations of the [Basel sum](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/ZetaValues.lean#L452) and the digamma series ([LiDigamma](https://researchai.dev/lean/LiDigamma/), [ATLAS](https://github.com/Deicyde/atlas-lean/blob/1e3f5c13cb034cbe231d3de576b3d03bf773d9d4/MathlibExt/Analysis/SpecialFunctions/Gamma/Digamma.lean#L398), and [Anthropic’s Zeta23](https://github.com/anthropics/zeta-23-lean/blob/cac1c55684ee31ed76a4c0573e974c01794851c5/Zeta23/GammaFacts/Series.lean#L492) off the complex integers) concern ingredients, not the two composite questions. These proofs are not imported.
