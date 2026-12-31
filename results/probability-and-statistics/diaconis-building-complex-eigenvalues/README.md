# Complex eigenvalues for a building walk (1998)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1579

**Status:** Proof. **Significance:** ★★★★.

[Diaconis, ICM 1998, §4, p. 196](https://ems.press/content/book-chapter-files/27104#page=10) asks whether a face-projection walk on a spherical building can have nonreal eigenvalues. The full flags of the four-dimensional binary vector space, with equal weights on four specified vertices, give a 315-state example and an exact nonreal conjugate pair. The nonreal pair persists after making all admissible face probabilities positive. No minimal rank or number of vertices is claimed.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/04067772d09c66a0db49790e8a6b8edd318d8a33/results/probability-and-statistics/diaconis-building-complex-eigenvalues/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/diaconis-building-complex-eigenvalues/note.pdf)

First published 26 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

## Formal verification

The 29 Lean modules verify `DB.diaconis_example` without additional mathematical premises: literal binary-vector subspaces and full flags, exact selected vertices, actual gallery adjacency and unique selected nearest projections, the stochastic matrix, the integer recurrence and determinant, the five simple roots of the quintic (three real and one nonreal conjugate pair), and the explicit nonzero eigenfunction on all full flags. The standard identification of full flags as the type A3 building is a classical mathematical fact, not a separate formalization of arbitrary building axioms.

The positive-weight companions `DB.actual_proper_positive` and `DB.actual_all_positive` are formally verified with two explicit established external theorem arguments:
- `DB.AllFaceProjections`: the standard unique nearest chamber in a face residue (Abramenko–Brown, Proposition 5.34; Tits §3.19).
- `DB.SpectralOpenness`: persistence of nonreal eigenvalues under sufficiently small entrywise perturbations of a finite real matrix (Texier, Proposition 1.1).

These inputs are not global axioms or premises of the original explicit example. An independent AI reviewer reconstructed the full finite model, checked the exact mathematical statements and application of the two prior theorems, and replayed all 29 modules. All 23 axiom reports involve only the standard axioms (or subsets of them): `propext`, `Classical.choice`, `Quot.sound`. No human expert review is claimed.

The [original integer verifier](verifier.js), preserved unchanged, checks the restricted 45-state recurrence and determinant using integer arithmetic. Run `node verifier.js`; the original numerical certificate agrees with the revised paper. The checked Lean proof additionally verifies the full flag space, every selected nearest projection and the exact polynomial argument.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order, writing build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Encoding Tables MaskEnumeration Flags Gallery FastTables \
  GraphChecksCommon GraphCheck0 GraphCheck1 GraphCheck2 GraphCheck3 \
  GraphCheck4 GraphCheck5 GraphCheck6 GraphCheck7 GraphCheck8 GraphProjection \
  Krylov PolynomialProof Quadratic Eigen Faces ChosenSpans FaceFamily Actual \
  ActualPositive MinorDet Independence Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
