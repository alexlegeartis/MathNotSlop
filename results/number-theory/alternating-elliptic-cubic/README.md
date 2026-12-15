# A cubic whose Galois group alternates on an elliptic curve

**Problem.** Let $P=(1,1)$ on $y^2=(x^2-4)(x-4/3)$. Determine the Galois group over $\mathbb Q$ of $Z^3-3Z-x(nP)$ for every $n\ne0$.

**Answer.** The cubic is always separable and irreducible. Its Galois group is $A_3$ for every odd $n$ and $S_3$ for every nonzero even $n$. There are no exceptional nonzero indices.

**Scope.** [The general specialization theorem](https://opensmallproblems.github.io/notes/semiabelian-specialization-galois-groups/) gives this pattern up to finitely many exceptions. Here direct descent settles every index independently. The square classes along the elliptic curve detect parity. For even multiples irreducibility follows from a rank-zero calculation by [Cohen and Pazuki's 3-isogeny descent](https://www.impan.pl/shop/publication/transaction/download/product/82564#page=4).

**Status:** Proof. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
