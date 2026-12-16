# Sharp powers in Philippon’s two logarithmic inequalities (2000)

Written by Alexey Kravatskiy.  
Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Original questions:** Patrice Philippon, [*Addendum à quelques remarques sur des questions d’approximation diophantienne* (2000), pp. 167–168, Conjecture and Remark (2)](https://doi.org/10.1017/S0004972700022127).

**Proof via reduction.** The real inequality for $\log|xy^B-1|$ holds for all admissible rational $x,y$ exactly when $B\ge5$. The finite-place inequality for $xy^B+1$ holds exactly when $B\ge3$. The proof gives explicit constants using [rational $abc$, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L113-L132). The exclusions of smaller powers are elementary. The infimum of the radical coefficient in the auxiliary bound without $h(y)$ is $B/(B-2)$ for $B\ge3$. These deductions are not formalized in Lean.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)

**AI Usage.** OpenAI Dot (GPT-6.3 Astra, Max reasoning) derived the valuation bounds and sharpness arguments, checked the primary sources, and drafted the note.
