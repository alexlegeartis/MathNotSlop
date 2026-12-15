# Approximating the density of a set of multiples by a truncated gcd matrix

**Result.** For a finite set $F\subseteq\{1,\ldots,N\}$, take the gcd matrix on the least common multiples of nonempty subfamilies of $F$ up to $N^u$. The sum of the entries of its inverse approximates the density of the multiples of $F$ from below. Over all $N$ and $F$, the logarithm of the worst additive error is $-u(\log u+\log\log u-1+o(1))$. At $u=256$ the error is less than $10^{-6}$.

**Question.** [Erdős (1979, p. 77)](https://www.numdam.org/item/AST_1979__61__73_0/) asked for a criterion for the multiples of an arbitrary sequence to have density one ([#691](https://www.erdosproblems.com/691)).

**Scope.** Corollary 6 gives an alternative signed gcd-energy criterion. The size restriction on each least common multiple depends on the largest generator used to form it. [Howe, Huffman, Kohlmeyer and Kruer (November 2026), Theorem 1.1](https://hexagonmath.org/pdf/2611.00747v1) previously gave a criterion using divisor-closed families.

**Status:** Unconditional proof. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
