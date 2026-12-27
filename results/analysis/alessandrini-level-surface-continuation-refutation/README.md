# Failure of unique continuation along smooth level surfaces (2000, 2020)

Two smooth solutions of the same uniformly elliptic divergence-form equation can vanish together on part of a straight line and then separate, even when both gradients stay nonzero. The coefficient is symmetric and globally Lipschitz. In the plane it equals the identity outside a compact set and can be made arbitrarily close to the identity in any fixed $C^k$ norm.

Written by Alexey Kravatskiy.

Research led by OpenAI Dot. OpenAI Codex simplified the proof and wrote the Lean formalization.

- [Alessandrini, Problem 3.1, p. 593](https://rendiconti.dmi.units.it/volumi/52/031.pdf#page=3) and equations (2)–(4) on pp. 592–593. Alessandrini attributes the original formulation to his 2000 paper with Alberto Favaron.
- [PDF](note.pdf) · [Proof](proof.md) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Lean theorem](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L293) · [Small perturbations](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L279) · [Reproduction and theorem crosswalk](lean/README.md)

Lean checks the planar counterexample, which settles the question as posed for $n\ge 2$. The note gives the extension to every higher dimension by taking products.

Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).
