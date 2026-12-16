# Three gcd inequalities of Yasufuku (2012)

**Proof via reduction.** [Solution](solution.md) · [Paper](note.pdf) · [TeX](note.tex)

[Yu Yasufuku, *Integral points and Vojta’s conjecture on rational surfaces*, §4 (2012)](https://www.cck.dendai.ac.jp/~yasufuku/vojtaP2.pdf#page=15) asks for gcd bounds for integral points on a line–conic complement and an elliptic-cubic complement, as well as for points integral along only two sides of a triangle. Applying [OpenAI’s effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L211-L269) to the corresponding point blowup proves all three for every fixed number field and set of places. It computes the exceptional curves, and in the two-line case each prime outside the given set contributes only once.

Yasufuku gave the conditional reduction; this note makes the contact and height comparisons explicit. The point-blowup estimate over \(\mathbb Q\) for the coordinate boundary already appears in the earlier [Silverman note](../silverman-near-units-sharp-gcd/). No Lean formalization is claimed.

Posted by Alexey Kravatskiy.

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**AI Usage.** OpenAI Dot (Astra 6.3, Max reasoning) developed the proof and drafted the note.

**AI Reviewers.** A separate OpenAI Dot pass checked the boundary models, height comparisons, and exceptional set.
