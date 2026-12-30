# Full Strong Hypercontractivity on Stratified Lie Groups (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Nathaniel Eldredge, [*Strong hypercontractivity and strong logarithmic Sobolev inequalities for log-subharmonic functions on stratified Lie groups*](https://doi.org/10.1016/j.na.2017.11.003), *Nonlinear Analysis* 168 (2018), 1–26, asks in [Remark 1.4 of arXiv v1 (2017)](https://arxiv.org/pdf/1706.07517v1#page=8) whether the stronger input integrability hypothesis is necessary:

> if (sHC) holds for all $f\in\mathrm{LSH}\cap L^q$ then in fact it holds for all $f\in\mathrm{LSH}\cap L^p$.

Here $0<p\le q<\infty$.

## Result and scope

The estimate
$$
\|D_t f\|_q\le e^{\beta(1/p-1/q)}\|f\|_p,
\qquad t\ge c\log(q/p),
$$
extends with exactly the same constants $c,\beta$ and all positive exponents on every stratified Lie group satisfying the original partial inequality. Here $D_t f=f\circ\delta_{e^{-t}}$ and the norms use the heat-kernel probability measure.

A sharp Gaussian integrability estimate gives $D_t f\in L^u$ for every $0<u<p e^{2t}$ when $t>0$. Starting at an arbitrarily small positive time allows finitely many applications of the partial estimate, with telescoping constants. This extends the pointwise-growth and iteration strategy of Graczyk, Kemp and Loeb (2015) to the original stratified-group setting. No density statement or unconditional existence of the logarithmic Sobolev inequality is claimed.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the mathematical argument, the relevant prior work and the stated scope.
