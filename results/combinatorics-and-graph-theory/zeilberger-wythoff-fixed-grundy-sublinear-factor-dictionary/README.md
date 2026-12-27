# Sublinear exact characterization of Wythoff positions with Grundy values two and three (2012)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Zeilberger, 30 April 2012, optional challenges 2 and 3](https://sites.math.rutgers.edu/~zeilberg/math640_12.html) asks for faster characterizations of the positions with Grundy values two and three. We give one shared unconditional exact theorem for any fixed finite Grundy cutoff, proving polynomial factor complexity of the normalized row word and an (O_g(N^{1-\varepsilon_g}\log(N+2))) deterministic arithmetic algorithm. This improves the previously unconditional linear sparse scan asymptotically; it does not prove a logarithmic algorithm, an elementary formula, or Nivasch's conditional convergence theorem. The conservative exponent is very small, and no measured speed benefit is claimed.

The historical offers were $30 and $35, respectively; current eligibility, sponsor interpretation and payment are unconfirmed. The fourth challenge with an arbitrary growing Grundy value is not settled by this theorem.

[PDF](note.pdf) · [Proof](proof.md) · [LaTeX](note.tex) · [References](refs.bib) · [Reference Python diagnostic](check.py)

Run `python check.py` for the deterministic small correctness checks. The worst-case analysis uses exact symbol tries and balanced comparison trees rather than relying on hash performance. No Lean formalization or human peer review is claimed for this result. Independent OpenAI Dot review checked the argument.


[Reproducible certificate](check.py).
