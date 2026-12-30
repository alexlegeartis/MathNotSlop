# Lacunary Cycle Weights Refute Lugo's Cesàro-Mean Conjecture (2009)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

For a sequence of positive cycle weights $\sigma=(\sigma_k)_{k\ge1}$, the weight of $\pi\in S_n$ is $w(\pi)=\prod_\gamma \sigma_{|\gamma|}$, with the product over cycles, and its probability is proportional to this weight. Write $K_n$ for its cycle count.

Michael Lugo, [*Profiles of Permutations*](https://doi.org/10.37236/188) (2009), asked whether for nonnegative weights with $\lim_{n\to\infty} n^{-1}\sum_{k\le n}\sigma_k=\alpha$, weighted permutations

> have an asymptotically Gaussian number of cycles as $n\to\infty$, with mean and variance asymptotic to $\alpha\log n$.

This is Conjecture 4.1 of [arXiv v1, p. 18](https://arxiv.org/pdf/0907.5351v1#page=18) and the [journal version, p. 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r99/pdf#page=16), repeated as [Conjecture 4.4.1, p. 105](https://www2.math.upenn.edu/~pemantle/papers/Student-theses/Lugo100407.pdf#page=117) (PDF p. 117) in his 2010 dissertation. The discussion on p. 109 (PDF p. 121) leaves de-Boltzmannization open. There is no upper bound hypothesis; the counterexample has strictly positive weights and does not address the bounded-weight subcase.

## Result and scope

For any $0<\alpha<1$ and $0<\delta<1-\alpha$, let $N_j=2^{2^j}$ and choose
$$
\sigma_k=\alpha+\sum_{j\ge1} N_j^{1-\delta}\boldsymbol 1_{\{k=N_j\}}.
$$
The weights have Cesàro mean $\alpha+O(n^{-\delta})$ and $\sum_k|\sigma_k-\alpha|/k<\infty$, but $K_{N_j}$ converges to $1$ in probability and in every positive moment. This refutes the proposed Gaussian limit and the mean and variance predictions. The same weights have the predicted central limit theorem along $m_j=N_j^{3/2}$. The critical-height variant yields a two-point limit of $K_{N_j}/\log N_j$.

The proof credits the known cycle-index formula, the Boltzmannized Poisson law and the coefficient convolution of Betz, Ueltschi and Velenik. It does not claim to refute results with additional regularity hypotheses, including Zhao's formal asymptotically Ewens theorem. The complementary subsequence and critical mixture illustrate the same mechanism, not additional historical questions.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the mathematical arguments, the relevant prior work and the stated scope.
