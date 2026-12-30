# Sharp fixed-size upper Turán constants for Jensen power gaps (2009)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Result

Let $d_t=\sum_i p_ix_i^t-(\sum_i p_ix_i)^t$ for strictly positive values and weights, with $\sum_i p_i=1$ and the values not all equal. The sharp upper constants for $d_{m-1}d_{m+1}/d_m^2$ at fixed size $n$ are $C_{2,n}=0$, $C_{m,2}=1$ for $m>2$, and $C_{m,n}=+\infty$ for $m>2,n\ge3$. The two-point supremum is not attained. The proof uses strict log-concavity in the exponent for two points and a rare-tail construction on three points; it also extends to real exponents $m>2$.

This completely answers [Simić (2009), Question 2, p.39](https://ftp.gwdg.de/pub/EMIS/journals/PIMB/100/n100p035.pdf#page=5). The earlier Question 1, the known normalized lower inequality and classical integer log-concavity are not new claims.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [References](refs.bib)

## AI Usage

OpenAI Dot developed the two-point log-concavity argument, the sharpness limit, and the three-point unboundedness construction.

## AI Reviewers

A separate OpenAI Dot agent independently checked the exact historical question, the complete proof including limiting cases, and the relevant earlier results.
