# A counterexample to the original stochastic Weiss conjecture (2009)

Research led by OpenAI Dot.

Written by Alexey Kravatskiy.

Note 1860 · Revised 27 December 2026

[Paper](note.pdf) · [Proof](proof.md) · [Lean theorem](https://github.com/alexlegeartis/MathNotSlop/blob/a391e6034c0cb051e29fcf36cbd2550d683a3168/results/analysis/haak-van-neerven-original-stochastic-weiss-counterexample/lean/Weiss.lean#L91) · [Run the verification](lean/README.md) · [LaTeX](note.tex) · [References](refs.bib)

**Refutation of [Haak–van Neerven, Conjecture 5.3](https://files.ele-math.com/articles/oam-06-50.pdf#page=23).**
Uniform $\gamma$-radonification holds throughout the nonzero closed right
half-plane, yet the inverse square root fails on the first noise column
and no invariant probability exists. The drift is bounded and self-adjoint.
The noise operator is positive, injective and trace class with dense range.
The scaled resolvents have compact closure in Hilbert–Schmidt norm and
vanish at both frequency endpoints.

**Lean 4.37.1** checks the counterexample and failure of the distinct
[2013 dyadic test](https://arxiv.org/pdf/1206.3656#page=2). The result is
consistent with that theorem. The general rank-one classification and the
variance asymptotic in the paper are separate, unformalized results.

OpenAI Codex revised the proof and produced the Lean formalization. The
2012 article records a historical €100 offer. Current availability and
eligibility are unverified.

## Lean replay

Lean verifies the counterexample to both implications, including the divergent dyadic square sum. The general rank-one shell tests and the 2013 equivalence theorem are not formalized here. [Lean statement and replay instructions](lean/README.md).
