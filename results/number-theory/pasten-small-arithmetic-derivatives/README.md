# Effective bounds for small arithmetic derivatives

**Problem.** How small can a nondegenerate arithmetic derivative be on a coprime triple $a+b=c$? [Pasten's Small Derivatives Conjecture (2022), Conjecture 3.9](https://arxiv.org/pdf/2106.16165#page=8) asks whether an exponent below one suffices outside its stated exceptional family.

**Answer.** Every exponent $\eta>1/2$ suffices, with an explicit cutoff, using [OpenAI's rational abc theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L123-L131). Pasten's previous full-abc implication gave $\eta>3/4$. The improvement comes from choosing the two omitted prime coordinates in the degenerate lattice, rather than fixing just one retained coordinate.

**Lower bounds.** Green and Sawhney's theorem on Gaussian primes rules out every exponent below $1/4$. A separate family has exact minimum $(p+1)/2$ at height $p^2+1$ when $p$ and $(p^2+1)/2$ are both prime. This gives sharpness below $1/2$ only under the corresponding case of Schinzel's Hypothesis H. The endpoint $\eta=1/2$ is not decided.

**Status:** Proof via reduction, with a separate lower bound independent of abc. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
