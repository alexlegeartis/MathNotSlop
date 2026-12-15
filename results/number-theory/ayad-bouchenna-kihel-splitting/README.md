# Ayad–Bouchenna–Kihel’s Prime-Splitting Conjecture (2017)

**Problem.** Does the number of residue classes with index divisible by a prime determine its special splitting type? This is [Ayad–Bouchenna–Kihel, Conjecture 3.10 (2017), p. 210](https://www.numdam.org/item/10.5802/jtnb.976.pdf#page=11). The conjecture excludes common index divisors and fields of degree below three.

**Answer: No.** The biquadratic fields $\mathbb Q(\sqrt7,\sqrt2)$ and $\mathbb Q(\sqrt7,\sqrt3)$ both give index count $57$ at $p=3$, but their respective splitting types are $(1,2,2)$ and $(2,1,2)$, with entries given by ramification index, residue degree, and number of primes. The prime $3$ is not a common index divisor in either field. The collision is already implicit in Table 3.1 of the original article; the proof gives fields that realize it and shows that degree four is minimal. A second example occurs at $p=2$ in two abelian octic fields.

**Status:** Counterexample. Unconditional written proof; no Lean formalization.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
