# Short intervals in Chinese remainder sets (2006)

**Problem.** Cilleruelo and Granville (2006), [Conjecture 10](https://dms.umontreal.ca/~andrew/PDF/Conjavi.pdf#page=9): if at most $d$ residues are prescribed modulo each maximal prime power dividing $b$, can an interval of length $b^{1-\varepsilon}$ contain only a bounded number of matching integers, uniformly in $b$ and the classes?

**Answer.** Yes. The effective truncated Vojta inequality applied on a resolution of the diagonal arrangement gives the required uniform bound. The same proof answers Cilleruelo–Granville Conjectures 9 and 11, Croot's Question 6 (2006), and the Konyagin–Steger endpoint (1994) for primitive polynomial congruences.

**Status.** Proof via reduction to [OpenAI's effective truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). The reduction is not formalized in Lean.

[Proof](solution.md) · [PDF](note.pdf)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/). Posted by Alexey Kravatskiy.

Assisted by OpenAI Dot.
