# Primitive majorants of arbitrary integer sequences

**Problem.** [Erdős, Sárközy and Szemerédi (1970), p. 37](https://www.renyi.hu/~p_erdos/1970-09.pdf#page=3), [Erdős problem 892, first question](https://www.erdosproblems.com/892): which strictly increasing sequences of positive integers $b_i$ admit a primitive sequence $a_1<a_2<\cdots$ with $a_i=O(b_i)$?

**Answer.** For each prefix of length $h$, compute the least positive integer $R_h$ passing the fractional chain test in the [proof](solution.md). Only integers through $2h$ enter the test. The required condition is $\sup_h R_h<\infty$.

**Scope.** A deterministic polynomial-time algorithm constructs a primitive finite tuple within an absolute factor of the best possible dilation. The infinite criterion requires a uniform bound across all prefixes. This is a new rounding result, not a claim of priority over earlier finite-obstruction criteria, and concerns the general domination question rather than the two companion questions.

**Status:** Unconditional proof. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Small exact checks](check.py)
