# Finite means for least primitive roots (Erdős, 1961)

Written by Alexey Kravatskiy.  
Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Original question:** Erdős, [1961, p. 11](https://www.renyi.hu/~p_erdos/1961-23.pdf#page=2), with the exact English asymptotic on [p. 233 of his 1965 survey](https://www.renyi.hu/~p_erdos/1965-17.pdf#page=39).

**Proof via reduction.** From the December 2026 formal ERH for Dedekind zeta functions and Dirichlet $L$-functions, the least primitive root and the least prime primitive root modulo $p$ both have finite positive limiting means over prime moduli. Every fixed positive moment converges. The proof bounds the proportion with least prime primitive root larger than $y$ by $O_A(y^{-A})$ for each fixed $A>0$, uniformly in the sampling range. It does not concern moduli $p^2$ or $2p^2$.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)

**AI Usage.** OpenAI Dot (Astra 6.3, Max reasoning) developed and drafted the argument. The new implication is not formalized in Lean; the pinned formal ERH input is identified in the proof.
