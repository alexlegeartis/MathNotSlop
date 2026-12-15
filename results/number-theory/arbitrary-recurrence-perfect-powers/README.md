# Perfect Powers in Arbitrary Integer Linear Recurrences

**Question.** Given an integer linear recurrence with constant integer coefficients, can we decide whether infinitely many terms are perfect powers, allowing the exponent to vary? Can we determine the indices even when roots repeat or no root is dominant?

**Answer.** Yes, using [OpenAI, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). There is an effective description of all indices, including an algorithm to list them when finite. One can also decide whether there are infinitely many distinct perfect-power values. Among $0\le n<N$ their number is $\rho N+c\sqrt N+O_u(N^{1/3})$, with computable rational $\rho$ and real algebraic $c\ge0$.

**Status:** Proof via reduction. Not formalized in Lean.

**Scope.** We count indices where $u_n=y^d$ for some integer $y$ and $d\ge2$, including $0,1,-1$. The result concerns indices, not all pairs $(n,d)$. The answer need not be ultimately periodic. It extends [the simple-recurrence result](https://opensmallproblems.github.io/notes/simple-recurrence-perfect-powers/) and addresses the question of relaxing dominance in [Bugeaud and Kaneko (2019)](https://irma.math.unistra.fr/~bugeaud/travaux/BuKaLRS1.pdf#page=2).

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
