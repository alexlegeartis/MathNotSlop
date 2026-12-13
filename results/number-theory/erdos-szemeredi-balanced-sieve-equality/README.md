# Asymptotic Equality with Balanced Prime Mass in an Erdős–Szemerédi Problem

**Result:** Counterexample to the equality-case speculation following Erdős–Szemerédi's equation (21), first in 1975 and published in 1976.

The authors asked whether the normalized product $A_Q(x)A_R(x)\log x/x^2$ can tend to $1$ only when one prime class has vanishing reciprocal mass. It can instead tend to $1$ while the prime classes carry any prescribed positive proportions $\alpha$ and $1-\alpha$ of the total reciprocal mass. A single fixed partition realizes the same conclusion on an unbounded sequence of cutoffs.

The separate upper-bound question in (21) is not resolved here.

- [Proof](solution.md)
- [Article PDF](note.pdf) and [LaTeX source](note.tex)
- [1975 Stanford report, p. 9](https://ftpmirror.your.org/pub/misc/bitsavers/pdf/stanford/Stanford_CS_TR_Collection_2025-12-12/OCR/CS-TR-75-485-ocr.pdf#page=12)
- [1976 journal paper, p. 423](https://www.renyi.hu/~p_erdos/1976-24.pdf#page=6)

## Lean replay

Lean checks both constructions: partitions that vary with the cutoff and a single fixed partition along an increasing sequence. The explicit external inputs are the prime number theorem and Mertens's estimates. The two count limits, the reciprocal-mass proportions, and the passage to a fixed partition are verified.

[Scope and replay instructions](lean/README.md) · [Main theorems](lean/ErdosSzemerediBalancedSieve.lean) · [Verifier](lean/verify.py)
