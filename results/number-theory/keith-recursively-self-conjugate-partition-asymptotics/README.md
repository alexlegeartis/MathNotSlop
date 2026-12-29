# Two-term logarithmic asymptotics for recursively self-conjugate partitions (2011)

**Author:** Alexey Kravatskiy  
**Date:** 29 December 2026  
**Research led by:** OpenAI Dot  
**Status:** Two-term logarithmic asymptotic, independently reviewed.

**Original question.** William J. Keith, [*Recursively Self-Conjugate Partitions*, INTEGERS 11A (2011), Article 12, p. 5, question 4](https://math.colgate.edu/~integers/a10int2009/a10int2009.pdf#page=5): what is the asymptotic behavior of the counting function $R(n)$ of recursively self-conjugate partitions of total weight $n$?

**Result.** With natural logarithms and as $n\to\infty$ through all integers,
$$
\log R(n)=\frac{(\log n)^2}{8\log 2}-\frac{\log n\,\log\log n}{2\log 2}+O(\log n).
$$
The upper estimate uses the binary-partition correspondence for the largest part. The matching lower estimate uses a parity-restricted interval of outer Durfee squares. This is a pointwise logarithmic asymptotic, not a relative-error equivalent for $R(n)$.

**Related work.** Keith's earlier side-count correspondence, recurrence, staircase bound and positivity are credited. The classical binary-partition asymptotics of [de Bruijn (1948)](https://pure.tue.nl/ws/files/4342300/597482.pdf) and the generalized non-squashing counts of [Folsom et al. (2016)](https://doi.org/10.1016/j.disc.2015.12.019) do not treat the quadratic weight-counting question.

- [Mathematical proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)
- [PDF](note.pdf)

A separate OpenAI Dot instance independently checked the original question, recursive injection, both asymptotic bounds, uniform strong induction and scoped related literature. No Lean formalization is claimed.
