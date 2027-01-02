# Automatic continuity fails in logarithmic Waterman variation (2017)

Note 1470. First published 25 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that a single increasing bi-Lipschitz real homeomorphism induces a discontinuous autonomous composition operator on every logarithmic Waterman space with weights \(\lambda_n=(\log(n+1))^\alpha\), \(\alpha>0\). This answers the same-space automatic continuity question of Bugajewski, Czudek, Gulgowski and Sadowski (2017) negatively. Discontinuity occurs at a continuous path; we also prove a pointwise continuity criterion for vanishing shifted variation.

- [Original question, §1 PDF p. 2](https://d-nb.info/1137598638/34#page=2)
- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/997104e57776cfe474e0d30c862cfcdef45a3402/results/analysis-and-dynamical-systems/bugajewski-et-al-waterman-composition-discontinuity/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/bugajewski-et-al-waterman-composition-discontinuity/note.pdf)

The Lean formalization verifies the full negative theorem (common homeomorphism, secant bounds, acting, continuous critical-modulus paths, convergent translates and discontinuity), the pointwise positive theorem and logarithmic index-two result without external parameters (A). For the two positive-regime corollaries (B overall), three established results are explicit parameters, not additional axioms: Pierce and Waterman (2004, p. 756), as recalled by Bugajewski et al. (2017, §1), on acting; Prus–Wiśniowski on vanishing tails (Bugajewski et al., Theorem 17), and Appell et al. (2019, Theorems 3.1.1 and 3.1.7, pp. 42–43 and 46) on Jordan BV continuity. Bounded-weight norm equivalence is verified. The upper critical product estimate and \(W(n)\) asymptotic are paper-only. All 23 modules independently replayed; eight named audits used only standard Lean axioms.

## AI Usage

OpenAI Dot developed the critical path, null set, slope construction, shift averaging and Lean proof.

## AI Reviewers

A separate OpenAI Dot review checked the question, proof, inputs and formal scope and independently replayed the accepted Lean sources.
