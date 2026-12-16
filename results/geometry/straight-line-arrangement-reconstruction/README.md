# Reconstruction of projective line arrangements from triangles (2001)

Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Question (Q1): unrestricted reconstruction

[Question (Q1) of Forge and Ramírez Alfonsín](https://doi.org/10.1016/S0012-365X(00)00185-0): non-reconstruction from triangle incidences starts at seven lines in general and nine lines for simple arrangements. All positive cases admit real straight-line witnesses.

[Proof (PDF)](note.pdf) · [Markdown proof](solution.md) · [LaTeX source](note.tex)


- `verify.py`: exact integer replay of the four straight-line pairs and of the order-eight simple certificate.
- `eight-words.txt`: the 135 independently generated seven-wire words giving different triangle-incidence graphs, one for each simple projective type at order eight.

Run `python3 verify.py` in this directory. The independently generated word list has SHA-256 `d2452c58aa2b036defe5cb42f7891bc4cc2411c5e95c28933987e5de16168183`. The argument uses only the published count of 135 from the Finschi catalogue and does not redistribute the catalogue.

## Question (Q2): triangle-minimal arrangements

Two simple arrangements of eleven projective pseudolines have eleven triangles each and the same triangle-incidence graph, but different face-size vectors. This refutes Q2. The examples are specified by wiring words; we do not assert stretchability or minimal counterexample order.

[Proof (PDF)](triangle-minimal.pdf) · [Markdown proof](triangle-minimal.md) · [LaTeX source](triangle-minimal.tex) · [Exact verifier](verify-triangle-minimal.py)

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) assisted with the proof and the certificate.
