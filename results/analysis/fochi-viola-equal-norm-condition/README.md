# The Equal-Norm Condition of Fochi and Viola (2013)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 637

**Status: Refuted.** Every real normed space of algebraic dimension at least four satisfies the condition (C), equivalently (C′), in [Fochi and Viola (2013), §2 and the discussion of Theorem 3](https://doi.org/10.1155/2013/878543). The four-dimensional sup norm shows that this property does not characterize inner-product norms. The authors' own three-dimensional example shows that four is the sharp universal threshold in the stated range of dimensions at least three. No classification of the individual three-dimensional norms satisfying the condition is claimed.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/04067772d09c66a0db49790e8a6b8edd318d8a33/results/analysis/fochi-viola-equal-norm-condition/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis/fochi-viola-equal-norm-condition/note.pdf) · [Citation](CITATION.bib)

First published 22 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

## Formal verification

The four Lean modules verify the exact equivalence of (C) and (C′), the lens and gauge geometry, continuous odd radial normalization, the four independent directions, and all required norm equalities. `FochiViola.characterization_refuted` and `FochiViola.sharp_threshold` take one explicit established external theorem argument, `FochiViola.BorsukUlam3`: a continuous map from the ordinary sphere S³ to ℝ³ takes equal values at some antipodal pair. The classical input is stated in Borsuk (1933), Satz II, and Matoušek (2003), [Theorem 2.1.1 (BU1a), p. 23](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/matousek1x.pdf#page=34). Its usual Euclidean topology agrees with the finite-product topology of the formal sphere. `FochiViola.sup4_not_inner_product` and `FochiViola.sup3_fails_C` have no additional mathematical theorem premise.

The earlier public [Lean formalization of the odd-map form of Borsuk–Ulam by Mario Ullrich](https://github.com/mario-ullrich/Lean-ContMeasurements/blob/4905ab37892a2488a4d11b0a803a445778d9d9db/BasicResults/BorsukUlam.lean#L433-L436) is a formalization of the classical input, not the Fochi–Viola question. It is not imported by the present proof, so the review classification of the full note remains B (established external theorem argument).

An independent AI reviewer checked the source question, the complete direct lens proof and the application of Borsuk–Ulam, and replayed all four modules. All 28 axiom reports involve only `propext`, `Classical.choice`, and `Quot.sound`. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order, writing build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Lens Sphere Sup Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
