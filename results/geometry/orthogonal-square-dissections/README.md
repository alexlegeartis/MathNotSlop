# Orthogonal dissections into squares

Part of [SLOP: Small and Large Open Problems in Mathematics with AI at scale](https://mathnotslop.github.io/).

[Eppstein (2023), Section 11](https://arxiv.org/pdf/2206.10675v2#page=16) asks when an orthogonal polygon can be dissected and reassembled by translations into squares, and how many output squares are necessary. This note gives a positive-semidefinite criterion and the exact minimum through the rational Witt index. If the Dehn matrix has rank \(r\), there are at most \(r+3\) squares; this bound is sharp at every rank. The number of arbitrary symmetric rank-one summands of positive area, a distinct algebraic question, is \(r\).

A companion result evaluates Eppstein's minimum-rank formula for rectangles with quarter-turns. No efficient algorithm or bound on the number of intermediate cut pieces is claimed.

[PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib) · [Citation](CITATION.bib)

AI Usage: OpenAI Dot derived the rational Witt-index formula and sharp square count. Independent root mathematical and primary-source audit passed; no formal proof assistant.

[Proof](proof.md)
