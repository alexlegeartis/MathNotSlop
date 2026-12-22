# Alternating-Path Projections for Duchi’s Matrix AM–GM Inequality (2012)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

**Status:** Companion construction. [De Sa (2020), §2.3](https://proceedings.neurips.cc/paper/2020/file/42299f06ee419aa5d9d07798b56779e2-Paper.pdf#page=5) already refuted the conjecture using six factors. [Liu (2026), Theorem 5.3 and Corollary 5.4](https://arxiv.org/html/2611.07649v1) proved the sharp leading exponential rate using path-Gram projection blocks over all permutations. Our balanced alternating-path variant uses dimension $(n+1)((n/2)!)^2$ for even $n$, compared with $n\,n!$ in Liu’s stated all-permutation implementation. It recovers the known exponential scale and gives the exact twelve-factor ratio $50094036377/61917364224$. This is neither a first refutation nor a new sharp-rate result. No fixed-parameter optimum is asserted.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [References](refs.bib) · [Citation](CITATION.bib) · [Original question](https://proceedings.mlr.press/v23/duchi12/duchi12.pdf#page=1)

[Exact recurrence verification](check_ratio.py).
