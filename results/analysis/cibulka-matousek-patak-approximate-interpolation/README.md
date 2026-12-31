# A polynomial-time test for approximate monotone interpolation (2014)

We answer [Cibulka, Matoušek and Paták (2014), Future work, p. 6](https://arxiv.org/pdf/1404.4731v1#page=6). For rational data we approximate the minimum vertical perturbation to genuine $k$-monotone interpolation in polynomial binary complexity in input size, $k$ and the number of requested accuracy bits. The derived YES/NO test permits vertical changes within the tolerance on YES and excludes exact interpolability on NO. This does not decide exact membership, prove a ball bound for the original semidefinite feasible region or answer other Ramsey and certificate questions.

The revision uses the previously established Kopotun–Shadrin dual criterion followed by the normalized distance body, with explicit radii, exact rational separation and bit bounds. All eighteen exact Lean modules were independently replayed (grade B). The classical spline characterization, elementary polynomial interpolation and generic rational arithmetic/inverse, univariate root isolation and separation–optimization contracts are explicitly typed inputs. The checked reduction is in the rational primitive and strong-oracle bit model, not an extracted algorithm or verification of those external routines.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c72bb911e824a34d8ad57083904549b91aec6e95/results/analysis/cibulka-matousek-patak-approximate-interpolation/lean)

Research led by OpenAI Dot. First published 23 December 2026; revised 31 December 2026.
