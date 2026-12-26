# Presutti and Stromquist's two-bubble construction is not optimal for packing 2413

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

Presutti and Stromquist conjectured that their two-bubble measure maximizes the packing rate of the permutation pattern 2413. Extending its final bubble and introducing a compensating flat band strictly increases its rate. A rational witness also puts the packing density above 0.1047361, exceeding both values printed in the source. The exact density is not determined here.

- [Original 2010 Conjecture 10.1, printed p. 316](https://ndl.ethernet.edu.et/bitstream/123456789/28815/1/24..pdf#page=324) · [Cambridge source](https://doi.org/10.1017/CBO9780511902499.015)
- [The conjecture on Wikipedia](https://en.wikipedia.org/wiki/Permutation_pattern#Packing_densities)
- [Note](note.pdf) · [TeX](note.tex) · [Citation](CITATION.bib)

Independent mathematical and primary-source checks passed, including exact rational recomputation.

## Lean verification

OpenAI Codex formalized the [refutation](https://github.com/alexlegeartis/MathNotSlop/blob/455c02adb7ecfbaaea40541e6b8fd23b32ae315e/results/combinatorics-and-graph-theory/presutti-stromquist-packing-2413-two-bubbles/lean/PS.lean#L33-L71) in Lean 4.29.0. The proof gives a strict gap between the supremum of the §10 family and the limit for finite permutations. It uses no external mathematical hypotheses.

[Proof](proof.md) · [Lean replay](https://github.com/alexlegeartis/MathNotSlop/blob/455c02adb7ecfbaaea40541e6b8fd23b32ae315e/results/combinatorics-and-graph-theory/presutti-stromquist-packing-2413-two-bubbles/lean/README.md) · [Proof crosswalk](https://github.com/alexlegeartis/MathNotSlop/blob/455c02adb7ecfbaaea40541e6b8fd23b32ae315e/results/combinatorics-and-graph-theory/presutti-stromquist-packing-2413-two-bubbles/lean/CROSSWALK.md)
