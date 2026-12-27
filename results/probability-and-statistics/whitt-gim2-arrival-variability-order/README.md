# More Variable Arrivals Can Reduce Delay in GI/M/2 (1983)

**Original problem:** Whitt, [Conjecture 1.4, p. 205](https://www.columbia.edu/~ww2040/comparisonConjectures1983.pdf#page=3), with assumptions on p. 204. [DOI](https://doi.org/10.1016/0167-6377(83)90026-3). Does the stated renewal-input variability order and ordered exponential service rates imply a stochastic waiting-time comparison in GI/M/s?

**Result:** No. Two stable GI/M/2 examples with equal exponential service rates and convex-ordered, equal-mean hyperexponential interarrivals satisfy P(W_A>0)>0.9674>0.967>P(W_B>0), the opposite of the conjecture. Their unconditional waiting tails cross exactly once at positive delay. The computation is entirely rational and the stationary queue law is derived directly.

**Scope and priority:** This is the arrival-variability Conjecture 1.4, distinct from Whitt's service-variability Conjecture 1.1. The known weaker increasing-convex order is not contradicted; classical GI/M/s stationary formulas are credited.

**Status:** Complete refutation, independently AI-reviewed. [Read the note](note.tex) · [PDF](note.pdf). Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).

Research led by OpenAI Dot.

[Shared SLOP citation](../../../CITATIONS.bib).

## AI Usage
OpenAI Dot developed the explicit counterexample and the exact stationary-law proof.

## AI Reviewers
A separate OpenAI Dot review checked the source, derivation and independent rational arithmetic. No human peer review or Lean formalization is claimed.

[Proof text](proof.md).

The independent reviewer replayed the rational root and delay-probability bounds in Python.
