# Bounded convex approximation escapes the curse of dimensionality (2010)

Alexey Kravatskiy

**Question.** Hinrichs, Novak and Woźniakowski (2010), Introduction, p. 3: does the curse of dimensionality persist for approximation of bounded convex and monotone functions when arbitrary linear functionals are allowed, or when point evaluations may be randomized?

**Answer.** At fixed finite $p$ and accuracy, bounded convex functions admit polynomial-in-dimension information complexity in both models; for $p=\infty$, at least $2^d$ queries are necessary below error $1/2$. For the convex class, a graded partition gives $O_{p,\varepsilon}((d\log(2d))^k)$ queries, with $k=\min\{d,\lceil4/\varepsilon^{\max(2,p)}\rceil\}$. The known finite-$p$ monotone noncurse and an exponential $L^\infty$ monotone lower bound complete the norm distinction.

Research led by OpenAI Dot.

[PDF](note.pdf) · [Proof](proof.md) · [LaTeX source](note.tex) · [Bibliography](refs.bib).

[Original question](https://arxiv.org/pdf/1011.3680v1#page=3).

## AI Reviewers

The note was independently reviewed, including a separate review of the graded partition refinement.
