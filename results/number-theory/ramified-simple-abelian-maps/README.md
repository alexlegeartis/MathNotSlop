# Computing maps into a ramified cover of a simple abelian variety

**Problem.** Can one compute the complete list of rational maps in [Javanpeykar's Theorem 1.6](https://arxiv.org/pdf/2112.11408#page=3), including constant maps?

**Answer.** Yes. Let $K$ be a presented finitely generated field of characteristic zero. Let $X\to A$ be a finite surjective non-étale map from a normal geometrically integral variety to an abelian variety simple over $K$. For any fixed geometrically integral $V/K$, we compute the finite set of rational maps $V\dashrightarrow X$ defined over $K$. No Galois hypothesis on the cover or list of Mordell–Weil generators is required.

**Scope.** Over a specified finite extension $L/K$ we require simplicity of $A_L$ over $L$. This holds for every such extension if $A$ is geometrically simple. Javanpeykar already proved qualitative finiteness of nonconstant maps for geometrically simple targets.

**Status:** Proof via reduction to [Kawamata's product theorem](https://www.numdam.org/article/CM_1981__43_2_253_0.pdf#page=6) and [effective weak Bombieri–Lang over finitely generated fields](https://opensmallproblems.github.io/notes/effective-weak-lang-fg/), using OpenAI's effective truncated Vojta inequality. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
