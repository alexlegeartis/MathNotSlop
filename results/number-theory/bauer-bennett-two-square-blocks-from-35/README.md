# Square Products of Two Disjoint Blocks of Consecutive Integers

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

**Proof via reduction for fixed lengths $35\le h\le L$.** Given two disjoint blocks of $h$ and $L$ consecutive positive integers, the product of all their entries can be a square for only finitely many pairs of starting points.

[Bauer and Bennett, p. 264](https://personal.math.ubc.ca/~bennett/Erdos-Graham.pdf#page=6) ask about lengths starting at four and report a private communication from P. G. Walsh concerning $(4,4)$ under $abc$. This note covers the large-length range, with no degree or parity restriction. It does not establish the entire conjecture or give a numerical bound on the starting points.

**Inputs.** [Theorem A of the OpenAI preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L269) is used as an external input, together with Siegel's finiteness theorem. The geometric obstruction uses discrete orthogonal polynomials and a count of odd preimages on $p$-adic disks and circles.

[Paper (PDF)](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex) · [Parameter check](verify.py)

## Reproduction

Run `python3 verify.py` with Python 3.8+ and assertions enabled. The expected output is `failed: []`. The script checks the numerical inequalities for all 159,895 length pairs with $35\le h\le L<600$ and a prime-interval bound used for $L\ge600$. It does not enumerate the integer solutions.

OpenAI Dot developed the proof and assisted with verification and writing.
