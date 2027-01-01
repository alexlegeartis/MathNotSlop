# Finite-sample and asymptotic error of the Metropolis–Hastings importance estimator (2018)

Note 958

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027

We prove that the stationary Metropolis–Hastings importance estimator need not satisfy the finite-sample bound conjectured by Rudolf and Sprungk (2018). At every fixed sample size, three states suffice for an arbitrarily large ratio of the scaled mean squared error to the asymptotic variance, even with normalized weights bounded by two. With a fixed unequal proposal on two states the error exceeds the conjectured bound for all sufficiently large sample sizes. Nevertheless the scaled error converges to the asymptotic variance for every bounded observable of finite asymptotic variance under stationary sampling; the normalized weights need not have finite second moments.

[Original question (Rudolf and Sprungk, Remark 21)](https://arxiv.org/pdf/1805.07174v1#page=17) · [Published paper, Remark 3.8](https://doi.org/10.1214/20-EJS1680) · [PDF](note.pdf) · [Proof](proof.md) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/a47c88609128c9898eec8148f75764684c477663/results/probability-and-statistics/rudolf-sprungk-importance-mse/lean) · [BibTeX](CITATION.bib)

All mathematical conclusions have been formally verified under the stated stationary state, conditional proposal law and normalized density assumptions. The examples use exact finite path laws; no claim is made to formalize the historical CLT or construct the infinite path-space measure. Earlier independent-proposal bounds under higher weight moments are credited in the note. Separate AI reviewers checked the source, proof, priority and code correspondence; the 23 Lean modules were independently replayed and the 38 reported conclusions use only standard Lean axioms. This is not human peer review.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/cf20dc321f2562f9f30b8bd7718168b232bf63a2/results/probability-and-statistics/rudolf-sprungk-importance-mse/note.pdf)
