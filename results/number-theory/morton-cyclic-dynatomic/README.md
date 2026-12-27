# Morton's question on third dynatomic Galois groups (1992)

Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

Morton asked whether any number field rules out the cyclic group of order six for the third dynatomic polynomial of every quadratic polynomial. The real cubic subfield of the seventh cyclotomic field has this property. It is the only cubic field with the property, and no smaller-degree field has it.

- [Proof (PDF)](note.pdf)
- [Markdown proof](solution.md)
- [LaTeX source](note.tex)
- [Exact arithmetic verification](verify.py)
- [Replay log](replay.txt)
- [File hashes](SHA256SUMS)

From this directory, run `python3 verify.py` to check the seven unit squares modulo four, both good-reduction counts and the explicit isogeny lift. No packages are required. The mathematical argument uses Morton's 1992 criterion; it does not assume a database rank or invoke the Birch and Swinnerton-Dyer conjecture.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) assisted with the proof and exact verification.

[verify.py](verify.py) checks the finite tables and the nonrational isogeny lift.
