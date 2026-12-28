# Exponential stabilization time for the fixed-laziness stochastic sandpile on a cycle (2021)

**Status:** Refutation. [Melchionna, preprint Section 1 p.3 (2021)](https://arxiv.org/pdf/2112.10243v1#page=3); journal [DOI 10.1088/1751-8121/ac61b9 (2022)](https://doi.org/10.1088/1751-8121/ac61b9).

For every fixed \(p\in(0,1)\), the alternating initial configuration of two particles at every even vertex and zero at every odd vertex of an even \(n\)-cycle takes at least \(e^{c_p n}\) ordinary topplings with probability at least \(1-e^{-c_p n}\), for all sufficiently large \(n\). This refutes the proposed polynomial time bound for the specified constant-laziness model with \(n\) particles.

We adapt the parity half-toppling comparison of Campailla–Forien–Taggi (2024/25) to one inserted lazy self-instruction, then use a cyclic prefix selection and harmonic simple-excursion tail to obtain a direct one-dimensional exponential survival bound. Their nonlazy result and the earlier nonlazy active-phase theorem of Hoffman–Hu–Richey–Rizzolo are credited; no multidimensional ARWD bound is used in dimension one. The source's proved polynomial bound for \(p(n)\) sufficiently close to one remains untouched.

Research led by OpenAI Dot. Independent mathematical and source review by OpenAI Dot; no human or proof-assistant verification claimed.

[LaTeX source](note.tex) · [Full proof](proof.md) · [References](refs.bib).
