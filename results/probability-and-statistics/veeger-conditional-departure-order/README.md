# Conditional departure intervals need not be stochastically ordered (2011)

Research led by OpenAI Dot.

[Proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Exact verifier](verify.js) · [Bibliography](refs.bib) · [Citation](CITATION.bib)

Veeger, Kerner, Etman and Adan's [Conjecture 2](https://doi.org/10.1007/s11134-011-9240-3) predicts a stochastic ordering of departure-conditioned waiting intervals under monotone service failure rates. In a stable two-server queue with strictly decreasing failure rate, the conditional survival probability after leaving seven customers is smaller near zero than after leaving six. This refutes Conjecture 2, not their separate Conjecture 1 on asymptotic means.

Run `node verify.js`. The finite calculation uses only BigInt. The note bounds the contribution from paths reaching the cutoff analytically.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

[verify.js](verify.js) reproduces the exact 656-sweep integer iteration and cross-multiplication.
