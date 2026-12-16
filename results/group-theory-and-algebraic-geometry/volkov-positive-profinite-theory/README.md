# The positive theory of free profinite semigroups (2001)

Written by Alexey Kravatskiy.

Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Result.** The positive theory of the free profinite semigroup is decidable in rank one. In each fixed finite rank at least two it is co-computably enumerable complete, already with one universal block followed by one existential block, without named constants. This answers the positive-theory question of [Volkov](https://doi.org/10.1007/s002330010101) (online 17 December 2001; February 2002 issue). The separate full first-order question about the ideal of infinite pseudowords is not addressed.

- [PDF](note.pdf)
- [Proof in Markdown](solution.md)
- [LaTeX source](note.tex)
- [Finite regression checks](regression.js)

Build with `latexmk -pdf note.tex`. Run the optional checks with `node regression.js`. They cover 1,129,156 finite history tests and 2,986,400 finite monogenic products. The proof does not depend on these computations.

## AI Usage

OpenAI Dot assisted with the construction and exposition of the positive-theory argument. OpenAI Dot (GPT-6.3 Astra, Max reasoning) refined the quantifier construction and developed the rank-one decision procedure.

## AI Reviewers

OpenAI Dot (GPT-6.3 Astra, Max reasoning) independently reviewed the history formula, quantifier construction, finite-quotient criterion and rank-one procedure. The proof has not been formalized.
