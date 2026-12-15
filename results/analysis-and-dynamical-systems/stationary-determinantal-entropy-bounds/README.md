# Convergent Entropy Bounds for Stationary Determinantal Processes

**Question.** [Lyons and Steif (2003), Question 9.4](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=53): do the [remote-past entropy bounds](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=37) converge on the line when both geometric means are positive? Can one get arbitrarily close lower bounds in higher dimensions?

**Answer.** Yes to both. On the line, comparing the original law with the law after a long run of ones bounds the error by two Toeplitz determinants. In every dimension, for any symbol $0\le f\le 1$, a different bound uses the entropy and kernel of one finite cube $B$:

$$
0\le H(X_B)/|B|-h(f)
\le \operatorname{tr} b(K_B)/|B|-\int b(f)
\longrightarrow 0,
$$

where $b$ is the binary entropy. This follows from relative entropy under measurement of finite fermionic states.

**Related question.** For nontrivial symbols on the line, the one-sided conditional probability has a version continuous almost surely exactly when both geometric means are positive. This addresses the almost sure, one-sided case of [Question 9.8](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=54), not continuity everywhere or two-sided conditioning.

[Proof (PDF)](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex)

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026
