# Erdős's Conjecture on the Span of Three Powerful Numbers (1976)

**Problem.** [Erdős (1976), p. 31](https://old.renyi.hu/~p_erdos/1976-39.pdf#page=7) asked whether $u_{n+2}-u_n>u_n^c$ for some fixed $c>0$, where $u_n$ is the $n$th powerful number.

**Answer.** Yes. For every triple of powerful integers $x<y<z$, we have $z-x>x^c$ for a computable rational $c>0$. The triples need not be arithmetic progressions.

**Proof.** The [moving binary-form inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L172-L197) gives the short proof of existence. The [effective truncated Vojta inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L252-L283) gives a computable exponent in a separate proof. A third argument proves $z-x>x^\theta$ for every $0<\theta<1/11$ once $x$ exceeds a computable threshold. We do not determine the optimal exponent.

**Status:** Alternative proof via reduction. Not formalized in Lean.

[An earlier note](../vojta-erdos-powerful-gap/) proves the same gap bound through effective Vojta on the projective plane. This note gives a shorter reduction and explains how to compute a positive exponent.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
