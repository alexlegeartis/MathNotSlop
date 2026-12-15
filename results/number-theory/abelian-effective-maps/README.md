# Computing maps to abelian varieties with prescribed contacts over number fields

**Problem.** Can one list all maps satisfying prescribed orders of contact with a divisor on an abelian variety, rather than only prove that there are finitely many?

**Answer.** Over a number field $K$, we compute every nonconstant $K$-defined near-map from a normal geometrically integral variety to a $K$-simple abelian variety satisfying the contact conditions. For an arbitrary abelian variety we compute all complex algebraic maps from a fixed smooth pointed curve with algebraic data when the specified image point lies outside the [exact exceptional set](https://opensmallproblems.github.io/notes/abelian-contact-exceptional/).

**Scope.** The boundary is reduced and ample, possibly singular. The order vectors form a decidable additive monoid containing no coordinate vector. This includes the strong Campana condition. [Bartsch's Theorem A](https://doi.org/10.1112/blms.70119) proves finiteness for geometrically simple targets and simple normal crossings Campana boundary over finitely generated fields of characteristic zero. The algorithm here is for number fields and does not require geometric simplicity.

**Status:** Proof via reduction to [OpenAI's effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271). Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
