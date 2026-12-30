# Presutti and Stromquist's two-bubble construction is not optimal for packing 2413

Alexey Kravatskiy

Research led by OpenAI Dot

Presutti and Stromquist conjectured that their two-bubble measure maximizes the packing rate of the permutation pattern 2413. [Ali Romman](https://doi.org/10.5281/zenodo.25175489) disproved that conjecture on 27 November 2026 ([merged proof](https://github.com/aliromman/math/pull/84)) with a corner-stationarity argument and a stronger lower bound, 0.1047363701829…. The present note gives a distinct analytic variation: extending the final bubble and introducing a compensating flat band strictly increases its rate. A separate rational witness exceeds both values printed in the source but not Romman's bound. The Lean proof also shows a uniform strict gap for the entire proposed family. Liu's [22 December 2026 preprint, version 2](https://hexagonmath.org/2612.04793v2), §5.3, Theorem 5.2, reports an exact density and unique maximizer; its global optimality proof and certificates are not independently checked here. The exact density is not determined by this note.

- [Original 2010 Conjecture 10.1, printed p. 316](https://ndl.ethernet.edu.et/server/api/core/bitstreams/a49fe666-c981-440f-b0d3-0b73b40574c6/content#page=324) · [Cambridge source](https://doi.org/10.1017/CBO9780511902499.015)
- [The conjecture on Wikipedia](https://en.wikipedia.org/wiki/Permutation_pattern#Packing_densities)
- [Note](note.pdf) · [TeX](note.tex) · [Citation](CITATION.bib)

Independent mathematical and primary-source checks passed, including exact rational recomputation.

## Lean verification

OpenAI Codex formalized the [refutation](https://github.com/alexlegeartis/MathNotSlop/blob/455c02adb7ecfbaaea40541e6b8fd23b32ae315e/results/combinatorics-and-graph-theory/presutti-stromquist-packing-2413-two-bubbles/lean/PS.lean#L33-L71) in Lean 4.29.0. The proof gives a strict gap between the supremum of the §10 family and the limit for finite permutations. It uses no external mathematical hypotheses.

[Proof](proof.md) · [Lean replay](https://github.com/alexlegeartis/MathNotSlop/blob/455c02adb7ecfbaaea40541e6b8fd23b32ae315e/results/combinatorics-and-graph-theory/presutti-stromquist-packing-2413-two-bubbles/lean/README.md) · [Proof crosswalk](https://github.com/alexlegeartis/MathNotSlop/blob/455c02adb7ecfbaaea40541e6b8fd23b32ae315e/results/combinatorics-and-graph-theory/presutti-stromquist-packing-2413-two-bubbles/lean/CROSSWALK.md)
