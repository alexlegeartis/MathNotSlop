# Trigonometric Determinantal Processes That Are Not Block Factors

**Question.** Does every stationary determinantal process with trigonometric symbol of degree $m$ arise from a fixed window of $m+1$ consecutive i.i.d. inputs? [Lyons and Steif (2003), Question 9.5](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=53); [Lyons (2014), Question 5.4](https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf#page=21).

**Answer.** No. On the unit circle take

$$
f(z)=\frac{1}{16}\left|z^2-\frac65 z+1\right|^2.
$$

This two-dependent process is not a block factor of **any** finite length. Its run probabilities give a generating function with a pole at an irrational angle on its circle of convergence, even after any fixed subsampling of the lengths. For a finite window such a pole would contradict cyclicity of the peripheral spectrum of a positive compact operator.

The proof gives examples of every degree $m\ge2$ and in every dimension. The [positive degree-one theorem of Broman](https://doi.org/10.1214/009117904000000595) is sharp. The obstruction concerns fixed finite windows, not Bernoulli isomorphisms.

[Proof (PDF)](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex)

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026
