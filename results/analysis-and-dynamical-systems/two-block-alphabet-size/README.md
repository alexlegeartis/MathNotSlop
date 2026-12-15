# Linear Dimension and Alphabet Size of Two-Block Factors

**Question.** If a binary process has an $n$-dimensional real matrix representation and is a two-block factor of i.i.d. inputs, do $n$ input states always suffice? [Drori (2005), §5, p. 38](https://www.researchgate.net/publication/305388128_On_a_Class_of_One-Dependent_Processes_and_Two-Block_Factors_of_Markov_Chains).

**Answer.** No. For every $3\le n\le k$ the minimal linear dimension can equal $n$ while the smallest input alphabet has size exactly $k$. Even independent randomization on transitions of a stationary Markov chain does not reduce the state count below $k$.

**Argument.** On a weighted cycle, the input probabilities telescope along runs of ones, leaving only three spectral terms. A nonnegative realization must nevertheless have the entire peripheral cycle. The latter obstruction is classical in positive realization theory; the construction meets the i.i.d. constraint with a deterministic binary output.

[Proof (PDF)](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex)

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026
