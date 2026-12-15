# Square Products of Two Disjoint Blocks of Consecutive Integers

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

**Proof via reduction for fixed lengths $15\le h\le L$.** Under the truncated Vojta inequality, given two disjoint blocks of $h$ and $L$ consecutive positive integers, the product of all their entries can be a square for only finitely many pairs of starting points.

[Bauer and Bennett, p. 264](https://personal.math.ubc.ca/~bennett/Erdos-Graham.pdf#page=6) ask about lengths starting at four and report a private communication from P. G. Walsh concerning $(4,4)$ under $abc$. They also prove infinitude for three or more blocks of length four. This revision lowers the previous threshold from 35 to 15 with no parity restriction and includes the proof for the entire new range. It does not establish the entire conjecture or give a numerical bound on the starting points.

**Inputs.** [Theorem A of the OpenAI preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L269) is used as an external input, together with Siegel's finiteness theorem. Section 2 reduces to rational functions. Sections 3–8 rule out these functions by counting odd preimages on $p$-adic disks and circles, including the case of inseparable reductions. Section 9 gives two analytic ranges for $L\ge600$.

[Paper (PDF)](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex) · [Parameter check](verify.py)

## Reproduction

Run `python3 verify.py` with Python 3.8+ and assertions enabled. The script checks all $171\,405$ pairs of lengths with $15\le h\le L<600$ (the first line covers $15\le h\le34$) and a prime-interval bound used for $L\ge600$. It does not enumerate the integer solutions. Expected output:

```text
checked: 11510 failed: []
checked: 159895 failed: []
```

OpenAI Dot developed the proof and assisted with verification and writing.

