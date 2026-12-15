# The Fourier Matrix of Order Nine Has No Complete Coupling

**Question.** Can a single random permutation realize the projection determinantal laws for every subset of characters of a cyclic group? [Lyons (2003), Section 11, pp. 205–206](https://rdlyons.pages.iu.edu/pdf/bases.pdf#page=41).

**Answer.** No. Already on $\mathbb Z_9$, the two-element image laws force a statistic of four-element images to be at least $-4$, but its prescribed mean is strictly smaller. The obstruction also applies to every finite group admitting a cyclic quotient of order nine.

[Proof (PDF)](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex) · [Integer check](verify.py)

Run `python3 verify.py` to reproduce the enumeration without dependencies.

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

[Minimality among cyclic groups](minimality.md) · [Exact verifier for orders 2–8](small.py)
