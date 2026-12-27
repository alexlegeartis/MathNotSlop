# Sharp inequalities for the Stanley partition function (2004)

**Status:** Proof. [Original question](https://qseries.org/fgarvan/papers/stanley3.pdf#page=12), Berkovich–Garvan, September 2004 preprint, revised March 2005, p. 12. We establish both sharp inequalities of Berkovich and Garvan for the even and odd Stanley partition differences. An explicit transformation and elementary contour estimate determine the signs relative to the leading asymptotic for every index at least 7000; an exact integer and rational certificate establishes all remaining indices. The proof does not invoke Meinardus's theorem or a Rademacher series.

Historical offer: 500 ¥ for an elementary proof of both; current standing and sponsor acceptance of complex calculus plus a finite computation remain unconfirmed. The original paper's leading Meinardus asymptotic is credited. No payout or proof-assistant claim.

[LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Exact certificate](certificate.py).

Research led by OpenAI Dot; independently reviewed, including exact certificate replay.

## Reproduction

Run `python3 certificate.py` with the standard library and assertions enabled. It verifies the finite integer and rational comparisons; numerical diagnostics are not part of the proof.
