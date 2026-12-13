# Translating prescribed strips to cover a disk

**Proof date:** 8 December 2026.

Every finite family of closed strips with total width at least 4.644205 times the radius can be individually translated to cover a disk, without changing orientations. The exact sufficient constant improves the bound \(\pi+2\) of [Smurov and Spivak (1998)](https://kvant.mccme.ru/pdf/1998/04/17.pdf). The proof averages a rotating cap estimate over the starting direction. The conjectured sharp threshold is \(\pi\).

[Proof PDF](note.pdf) · [Full proof](solution.md) · [LaTeX source](note.tex) · [Exact decimal check](check_decimal.py)

## Lean replay

[`ConversePlank.translates_cover_disk`](lean/PlanarConversePlank.lean) checks the finite covering theorem for every radius, with the exact threshold and its equality case. It keeps all prescribed widths and orientations modulo a half turn, including multiplicities. Only Mathlib is used. See the [replay instructions](lean/README.md).
