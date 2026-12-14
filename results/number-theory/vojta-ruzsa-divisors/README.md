# Ruzsa’s Near-Square Divisor Conjecture

**Area:** Number theory  
**Problem:** [Ruzsa's near-square divisor conjecture (Erdős–Rosenfeld, 1997, p. 358)](https://bibliotekanauki.pl/articles/1390928.pdf#page=6), [Erdős #886](https://www.erdosproblems.com/886). Is the number of divisors just above the square root bounded uniformly?  
**Result:** Yes, and more generally in every interval $[x,x(1+n^{-\varepsilon})]$ for fixed $\varepsilon>0$.
**Status:** Unconditional proof via [OpenAI’s truncated Vojta theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), Theorem A; includes Letendre’s all-centers extension.
**History:** Reduction recorded 8 December 2026; hypothesis discharged 14 December 2026.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)

## Lean replay

[Lean files and verification instructions](lean/README.md). The complete deduction is checked from the explicitly stated rational-product specialization of Vojta’s theorem (still a named input in the Lean replay), including the near-square interval in Erdős #886 and the bound uniform in Letendre’s parameter.
