# Effective exceptional sets for contact conditions on abelian varieties

**Problem.** Which points on an abelian variety must be excluded for uniform height bounds on Campana points, and can that set be computed?

**Answer.** Outside the marked divisors the exceptional points are exactly those on admissible positive-dimensional abelian translates. We compute finitely many subgroup directions witnessing all such points. The same set describes points on nonconstant admissible entire curves and the failure of finiteness for pointed algebraic maps from curves.

**Arithmetic bound.** Off this locus we compute $C$ such that $h(P)\le C(1+\log|\mathrm{Disc}(F)|/[F:\mathbb Q])$ over every extension $F/k$ of prescribed bounded degree. This exceptional locus is minimal when the field and the allowed places vary.

**Scope.** The boundary is reduced and ample, possibly singular. The allowed vectors of contact orders form a decidable additive monoid containing no coordinate vector. This includes strong and weak Campana conditions and Darmon divisibility. In particular the strong case implies both assertions of [Goel, Conjecture 5.2](https://hexagonmath.org/pdf/2612.01144v1#page=24).

**Status:** Proof via reduction. The geometric algorithm uses directional interpolation. The analytic characterization uses [Noguchi, Winkelmann and Yamanoi](https://arxiv.org/pdf/math/0405492#page=2), and the height bound uses [OpenAI's effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271). Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
