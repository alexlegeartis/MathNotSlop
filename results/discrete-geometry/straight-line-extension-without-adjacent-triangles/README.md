# An obstruction to extending a straight-line arrangement without adjacent triangles (1989)

Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

A simple arrangement of 15 real projective lines has no two triangles sharing a vertex, but none of its 4,287 possible simple straight one-line extensions preserves this property. The same realization admits a one-pseudoline extension. This answers the fixed straight analogue of Theorem 4 in [Ljubić, Roudneff and Sturmfels, §4, p. 29 (1989)](https://doi.org/10.1016/0097-3165(89)90003-4). The note does not address re-realizing the original arrangement or arbitrary pseudoline extensions.

[Proof (PDF)](note.pdf) · [Markdown proof](solution.md) · [LaTeX source](note.tex) · [Exact verifier](verify.py)

Run `python3 verify.py` for the complete integer replay, including the optional pseudoline certificate.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) assisted with the mathematical search, proof, and verification code.

## AI Reviewers

A separate OpenAI Dot computation checked the chamber count and all histogram entries using exact determinants. There is no Lean formalization.
