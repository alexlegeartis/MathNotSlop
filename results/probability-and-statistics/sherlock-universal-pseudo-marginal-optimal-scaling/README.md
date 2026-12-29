# A Universal Optimal-Scaling Bound for Pseudo-Marginal Metropolis (2014)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Original question

Chris Sherlock, *Optimal scaling for the pseudo-marginal random walk Metropolis: insensitivity to the noise generating mechanism*, [arXiv:1408.4344v1, p. 8, Section 3](https://arxiv.org/pdf/1408.4344v1#page=8), 19 August 2014; [arXiv:1408.4344v3, p. 9](https://arxiv.org/pdf/1408.4344v3#page=9); *Methodology and Computing in Applied Probability* 18 (2016), 869–884, [DOI 10.1007/s11009-015-9471-6](https://doi.org/10.1007/s11009-015-9471-6).

> “we conjecture that \(\hat\ell\leq 2\sqrt2\) whatever distribution of \(W\).”

The question asks for the upper bound without the original theorem's log-concavity assumption.

## Result and scope

For any real log-noise law independent of the proposed state, with \(\mathbb E e^{W^*}=1\), every maximizer of the original limiting expected squared jumping distance lies in \([a,2\sqrt2)\), where \(a\approx2.3812\) is the noise-free optimum. The upper endpoint is sharp over distributions. The new Fourier representation also gives sharp two-scale efficiency comparisons, with a worst-case ratio of approximately \(94.84\%\) within that interval. The Gaussian endpoint limit, the original tilt identity and lower-scaling comparison are credited to earlier work.

The statement concerns high-dimensional limiting expected squared jumping distance for independent pseudo-marginal noise at fixed law, not arbitrary finite-dimensional ESS, correlated or state-dependent noise, or varying computational cost. One original conjecture family.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher checked the proof, exact original source and scoped priority. Earlier acceptance and Gaussian endpoint results identified in the review are credited. This review does not establish absolute priority.

## Lean status

Not formalized.
