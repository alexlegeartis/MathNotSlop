# The density of separable integers (1978)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot. Elementary proof and Lean formalization by OpenAI Codex.

A positive integer is separable if its divisors above one can interlock with those of another positive integer. We prove $A(x)=o(x)$ for the unrestricted counting function asked about by [Erdős and Hall (1978), pp. 481–482](https://www.renyi.hu/~p_erdos/1978-26.pdf#page=4).

The [PDF](note.pdf) gives the short proof on pages 1–2 and the elementary argument for close divisors on pages 3–4. [Read the proof](proof.md) or see the [LaTeX source](note.tex) and [references](refs.bib).

The [Lean theorem](https://github.com/alexlegeartis/MathNotSlop/blob/486de11fbfc9ea241dae74796d25e9dbd593b2b4/results/number-theory/erdos-hall-separable-density/lean/ErdosHall.lean#L91-L104) covers real cutoffs. [Build instructions](lean/README.md) and the [proof crosswalk](lean/CROSSWALK.md) accompany the source.

Posted: 26 December 2026.
