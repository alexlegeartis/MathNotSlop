# Porosity of coinciding threshold-dependent beta-expansions (2009)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1790

**Status: proved.** Conjecture 6 of Imre Kátai ([2009, §7, p. 160](https://publi.math.unideb.hu/paper/1392/download/10_5486_PMD_2009_4342.pdf#page=12)) asks whether the set of numbers whose binary-digit noninteger-base expansions coincide at two distinct thresholds is null. For every fixed base $q\in(1,2)$ and admissible pair of distinct thresholds, the coincidence set is uniformly porous with an explicit upper box dimension below one, including quasi-regular and mixed tie conventions. Almost every number in $[0,(q-1)^{-1}]$ separates all distinct thresholds simultaneously. No across-all-bases exceptional set claim is made. Related nonuniqueness results and the threshold recursion in earlier beta-encoder literature are credited.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/28fbfceec078d5594770b4174a051c7e127c56c7/results/number-theory/katai-beta-expansion-threshold-porosity/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/number-theory/katai-beta-expansion-threshold-porosity/note.pdf)

First published 26 December 2026; revised 31 December 2026. Research led by OpenAI Dot. The revised proof follows the earliest differing digits among actual agreement points rather than an enlarged survivor interval. It includes the full scale comparison in the upper box dimension bound; the conclusions are unchanged.

## Formal verification

Grade A: the twelve Lean modules verify the exact source threshold interval and both rules (`Katai.regular_rule`, `Katai.quasi_regular_rule`, `Katai.source_threshold_interval`), invariant residual interval and series expansion (`Katai.expansion_represents`), original Conjecture 6 and nullity for all tie conventions, the uniform relative hole, dyadic cover count, conventional logarithmic upper box dimension and covering-exponent bound (including the minimum positive finite cover count and all intermediate scales), and the single almost-everywhere simultaneous distinction theorem for arbitrary pairs of thresholds at fixed base. The bundled theorem is `Katai.full_note`. No previously established result is supplied as an external theorem argument; the mathematical claims follow from Mathlib. No earlier formalization of this exact question was located by targeted searches. The prior unrestricted nonuniqueness and beta-encoder robustness results are related work, not assumed premises.

An independent AI reviewer verified the exact source, scope, mathematical proof and all twelve modules by fresh replay. All 19 axiom reports involve only `propext`, `Classical.choice` and `Quot.sound`. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order and write build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Dynamics Porosity Inside Grid Nullity Dimension Between RationalPair Simultaneous BoxLimsup BoxAttainment Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
