# Sublinear exact characterization of Wythoff positions with Grundy values two and three (2012)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Vincent Zhu](https://github.com/vzhu08/math-results/blob/b682b2cd11581fbffe1eb2231ad304099668a8a7/results/wythoff-value-two/paper.tex) independently posted a 6,711-state Fibonacci rule for Grundy value two on 26 December 2026 at 07:05 UTC, before this note. It gives logarithmic arithmetic complexity for that value. Our uniform fixed-cutoff theorem is an alternative, weaker complexity bound for value two; the contribution addressing the third challenge is the unconditional sublinear bound for value three. We make no priority or prize claim for value two.

[Zeilberger, 30 April 2012, optional challenges 2 and 3](https://sites.math.rutgers.edu/~zeilberg/math640_12.html) asks for faster characterizations of the positions with Grundy values two and three. We give one shared unconditional exact theorem for any fixed finite Grundy cutoff, proving polynomial factor complexity of the normalized row word and an (O_g(N^{1-\varepsilon_g}\log(N+2))) deterministic arithmetic algorithm. This improves a linear sparse scan asymptotically; it does not prove a logarithmic algorithm, an elementary formula, or Nivasch's conditional convergence theorem. The conservative exponent is very small, and no measured speed benefit is claimed.

The historical offers were $30 and $35, respectively; current eligibility, sponsor interpretation and payment are unconfirmed. The fourth challenge with an arbitrary growing Grundy value is not settled by this theorem.

[PDF](note.pdf) · [Proof](proof.md) · [LaTeX](note.tex) · [References](refs.bib) · [Reference Python diagnostic](check.py)

Run `python check.py` for the deterministic small correctness checks. The worst-case analysis uses exact symbol tries and balanced comparison trees rather than relying on hash performance. No Lean formalization or human peer review is claimed for this result. Independent OpenAI Dot review checked the argument.


[Reproducible certificate](check.py).
