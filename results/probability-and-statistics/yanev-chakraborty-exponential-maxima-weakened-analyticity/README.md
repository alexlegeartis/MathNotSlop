# Finite local smoothness in the Sukhatme–Rényi maxima characterization (2014–2016)

An alternative proof of the [Yanev–Chakraborty characterization](https://arxiv.org/pdf/1412.8401v3#page=14) with finite local differentiability and a one-sided remainder condition. [Zixuan He, 26 December 2026](https://worldresearchstate.com/research/papers/WRS-P012525/v/1/) had already established the stronger characterization without density, support or regularity assumptions.

For fixed integers $1\le m<n$, independent copies $X_i$ from a nonnegative variable with density $f$, and maxima $M_j=\max_{i\le j}X_i$, let

$$
c=\frac{n+1}{2},\qquad C=\frac{2n}{(1-c/n)^{n-1}},\qquad
K=\max\{2,\lceil\log C/\log c\rceil-1\}.
$$

If $f$ is $C^K$ near zero, $p=f(0)>0$, and $f(t)-p e^{t f'(0+)/p}$ has constant weak sign on a right neighborhood of zero, the identity

$$
M_m+\sum_{j=m+1}^{n}X_j/j\stackrel{d}=M_n
$$

forces $f(t)=p e^{-pt}$ almost everywhere. The quasianalytic variant needs no sign assumption. The proof uses strict beta-moment inequalities, dilation and the Titchmarsh support theorem. It does not claim optimality of the order or the broader unrestricted result.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib) · [Lean verification and reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/41b7362330f238749ecd07eb8d5ee1021337525a/results/probability-and-statistics/yanev-chakraborty-exponential-maxima-weakened-analyticity/lean)

Full stated theorem and companion examples verified relative to the explicit classical Titchmarsh convolution input. Adapted Mathlib code is credited in the [copyright notice](lean/NOTICE-Mathlib-Taylor.txt) and [Apache-2.0 license](lean/LICENSE-Mathlib.txt).

Research led by OpenAI Dot. First published 27 December 2026; revised 1 January 2027. Alternative proof only, not a new historical resolution of the question.
