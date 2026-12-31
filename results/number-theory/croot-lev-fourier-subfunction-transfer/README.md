# Fourier spectral closeness does not transfer subfunctions (2007)

Note 2581. Alexey Kravatskiy.

Research led by OpenAI Dot. First published 30 December 2026; revised 31 December 2026.

For every sufficiently large prime \(p\), two functions on \(\mathbb F_p\) with values in \([0,1]\) and the same mean \(1/2\) can have normalized Fourier coefficients within \(e^{-\sqrt{\log p}}\) of each other although a dominated subfunction of the first, of mean at least \(1/100\), is separated from every dominated subfunction of the second by at least \(c/(\log p\log\log p)\) at some nonzero frequency. The constant \(c>0\) is absolute.

This refutes the displayed [Problem 7.7 of Croot and Lev (2007), p. 24](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24) for every fixed \(A>0\) and \(B>1\), with \(\varepsilon=1/100\). No equality of the partner's mass is required. The rate is not asserted optimal, and the broader question concerning arbitrary smaller input tolerances is not addressed.

The revised equal-block binary parity proof, including the quantitative bound and the exact conversion to the original unnormalized convention, was independently verified in Lean without additional mathematical assumptions.

[Proof](proof.md) · [PDF](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/78b7e24ef93697fadc2a8682b8f82d8d65c9e4bf/results/number-theory/croot-lev-fourier-subfunction-transfer/lean) · [LaTeX source](note.tex) · [References](refs.bib) · [BibTeX](CITATION.bib)
