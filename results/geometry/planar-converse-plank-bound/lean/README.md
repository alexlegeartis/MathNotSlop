# Lean formalization

`ConversePlank.translates_cover_disk` proves the main finite covering theorem for every radius \(R>0\). For a real angle \(0<\psi<\pi/2\) with \(\sin\psi=1-\psi/\pi\), a total width at least \(R\pi/\cos\psi\) suffices. The resulting list of actual closed strips has the same widths and normal angles, modulo a half turn, including multiplicities. `ConversePlank.psi_exists` proves existence of a permitted angle. No assumption about the cover or a numerical constant is passed in. The published lower bound and countable-family remarks are not part of this replay.

## Replay

Use Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that environment run `lake env python3 /path/to/this/folder/verify.py`. The check builds the single Lean file and checks the axioms of both endpoints: `propext`, `Classical.choice`, and `Quot.sound` only.
