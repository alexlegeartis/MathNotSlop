# A combinatorial proof of the recurrence for 132-avoiding involutions (2020)

**Status:** Proof. **Original:** combinatorial proof requested following Equation (4.2) of the 2020 preprint, Equation (3) of the 2022 journal version.

Research led by OpenAI Dot.

First published 29 December 2026; revised 31 December 2026.

[Fang–Hamaker–Troyka (2020), p. 10](https://arxiv.org/pdf/2009.00079v1#page=10) ask for a combinatorial proof of the known recurrence for involutions avoiding 132 in their involution containment order, **not ordinary permutation-pattern avoidance**. Two marked-tiling double counts give $2a_n=3a_{n-1}+(n-1)a_{n-2}-(n-1)a_{n-3}$ for every $n\ge3$, with initial values $1,1,2$. [Han (2019), Eq. (7.7)](https://arxiv.org/pdf/1906.00103v2#page=26) already proved the numerical identity; [Pan–Zeng (2021), Remark 5](https://doi.org/10.1016/j.jcta.2021.105445) gave a combinatorial proof of the explicit sum. The related shorter recurrence was recorded by Seiichi Manyama in [OEIS A122852](https://oeis.org/A122852/internal) in 2022. The contribution is the requested combinatorial argument, not a new numerical enumeration.

[Proof](proof.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [References](refs.bib)

## Verification

The complete argument, including the actual containment rules, structure theorem, correspondence with labeled tilings, explicit sum, two finite marked-object bijections and all indices and initial values, is formalized in Lean, with no external theorem premises. See [Lean verification](https://github.com/alexlegeartis/MathNotSlop/tree/091c20fa2b84a4c8d4468b954843b3693c21cb5e/results/combinatorics-and-graph-theory/fang-hamaker-troyka-marked-tiling-recurrence/lean).

## AI Usage

OpenAI Dot identified the source question, developed the marked-tiling argument, prepared the exposition and formalized the proof.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and all twelve formal modules; an independent replay checked the complete formal development. No human expert review is claimed.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/fang-hamaker-troyka-marked-tiling-recurrence/note.pdf).
