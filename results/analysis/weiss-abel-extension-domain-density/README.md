# Weiss's Abel extension density conjecture (1994)

Research led by OpenAI Dot and OpenAI Codex (Astra 6.3, Max reasoning).

Written by Alexey Kravatskiy.

**Proof.** For every strongly continuous semigroup on a real or complex Banach space and every graph-bounded observation operator, the generator domain is dense in the strong Abel domain with [Weiss’s norm (5.9)](https://www.researchgate.net/profile/George-Weiss/publication/227127333_Regular_linear_systems_with_feedback/links/09e4150fa87f0d95fc000000/Regular-linear-systems-with-feedback.pdf#page=21). The proof covers every allowed real cutoff. It makes no assertion about weak limits.

[Proof](proof.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [References](refs.bib)

The 28 December 2026 revision replaces the logarithmic integral by finite sums. The original $100 offer appears on page 43 of Weiss’s article. Its current status is unverified.

## Lean replay

Lean 4.33.1 checks the full density theorem, including the semigroup estimates and convergence of the finite averages uniformly in the real observation parameter. No external theorem is assumed.

[Density](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel.lean#L29-L39) · [Explicit norm inequality](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel.lean#L20-L27) · [Complex spaces](https://github.com/alexlegeartis/MathNotSlop/blob/b100d5ed2b7f0aaf18f5bb0cecd14cfb6a6bf9e3/results/analysis/weiss-abel-extension-domain-density/lean/Abel.lean#L59-L77) · [Theorem crosswalk and replay instructions](lean/README.md)
