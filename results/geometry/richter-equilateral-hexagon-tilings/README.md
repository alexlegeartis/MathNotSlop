# Equilateral tilings of convex hexagons

Part of [SLOP: Small and Large Open Problems in Mathematics with AI at scale](https://mathnotslop.github.io/).

[Richter (2019), Section 1.2](https://arxiv.org/pdf/1903.10431v1#page=3) asked if his list of maximum-diversity hexagon dissections was complete, and conjectured that no translate-perfect dissection with 12 or 13 tiles exists. The note gives a new 13-tile optimum with a direct sweep verification. It also proves that both orders force translation repeats, by completing the hexagon to a triangle and checking the two relevant orders exactly.

[PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib) · [BibTeX citation](CITATION.bib) · [Exact verifier](verify.js)

## Replay

Save these published input files as bitrades15 and bitrades16:
- [Order 15](https://raw.githubusercontent.com/carlohamalainen/triangle_dissections/66c6871d2f0a7b8380c39c26a597a23f42232beb/dissections-sage/spherical_bitrades/spherical_bitrades_15): 89,472 bytes; Git blob ID 8baa2332382a2e9ddafe3c53791594d428a7a383.
- [Order 16](https://raw.githubusercontent.com/carlohamalainen/triangle_dissections/66c6871d2f0a7b8380c39c26a597a23f42232beb/dissections-sage/spherical_bitrades/spherical_bitrades_16): 314,772 bytes; Git blob ID 9c2d0a9cd727254530c2015413dc707cabd1b79f.

Run **node verify.js bitrades15 bitrades16**. No npm packages are required. This exact BigInt verifier agrees with the author's [corrected 2026 enumeration counts](https://github.com/carlohamalainen/triangle_dissections/issues/1).

[Proof](proof.md)
