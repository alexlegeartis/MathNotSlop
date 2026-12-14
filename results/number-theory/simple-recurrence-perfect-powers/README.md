# Perfect Powers in Simple Linear Recurrences without a Dominant Root

**Question.** Bugeaud and Kaneko [proved finiteness with a dominant root](https://www.math.tsukuba.ac.jp/~kanekoha/Kyushu_2019.pdf#page=2). What can replace dominance?

**Answer.** For a nondegenerate integer recurrence with irreducible minimal characteristic polynomial of degree at least two, one can compute the finite set of all indices at which the term is a perfect power. The exponent may vary. No root has to dominate at any place.

For every fixed $d\ge2$ and every simple recurrence over a number field $K$, one can compute the set of indices for which the term is a $d$-th power in $K$ as a finite set and finitely many arithmetic progressions. This includes zero terms and permits ratios of distinct roots to be roots of unity.

**Status:** Proof via reduction to [OpenAI, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), using [Goel, Proposition 6.2](https://github.com/david44hello/paper_skolem-problem-commutative-rings/blob/a0dbd83483b171417f1c4e4d04b7af6666142bed/paper/Goel_skolem_commutative_rings.pdf). The proof is not formalized in Lean.

**Scope:** The progression statement does not extend to arbitrary repeated roots: the square terms of $u_n=n$ occur at square indices. The all-exponent finiteness theorem requires nondegeneracy, as shown by $u_{2j}=u_{2j+1}=2^j$.

**Alexey Kravatskiy** · 14 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
