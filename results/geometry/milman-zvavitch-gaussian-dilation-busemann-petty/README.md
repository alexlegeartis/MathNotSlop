# The Gaussian dilation Busemann–Petty problem in dimensions five and six (2006/2008)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1083

**Status: Refuted.** [The Milman–Zvavitch Gaussian Dilation Problem](https://www.math.kent.edu/~zvavitch/zvavitch_sections_shifts_dilates.pdf#page=2) was left open in dimensions five and six in the 2006 preprint and the [2008 journal article](https://doi.org/10.1016/j.aam.2007.03.003). An exact three-latitude construction gives smooth positively curved origin-symmetric bodies for which every corresponding central section at every common dilation is ordered oppositely to the ambient Gaussian measure. The method works in all dimensions n≥5 for any positive continuous nonincreasing radial density, and ordinary section comparison survives centered-ball truncation. This answers the rotation-invariant part of [Lafi–Zvavitch Question 3](https://arxiv.org/html/2403.15682v2#S1), [the 2024 Oberwolfach first open problem, p. 3335](https://publications.mfo.de/bitstream/handle/mfo/4274/OWR_2024_58.pdf?isAllowed=y&sequence=1#page=35), and [Lafi's 2026 thesis, Problem 2, p. 96](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=kent1783528487096836&disposition=inline#page=103). The ordinary Gaussian theorem covers 2≤n≤4, and dimension one fails trivially. There is no claim about comparison to a ball or translated sections.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8605171482942c94f9a3f20bb0693945a9dc86cb/results/geometry/milman-zvavitch-gaussian-dilation-busemann-petty/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/milman-zvavitch-gaussian-dilation-busemann-petty/note.pdf) · [Citation](CITATION.bib)

First published 23 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

## Formal verification

The 15 Lean modules verify `MZ.milman_zvavitch_radial`, `MZ.milman_zvavitch_sets`, `MZ.milman_zvavitch_all_dimensions`, and the Gaussian and radial log-concave specializations, including actual radial sets, actual Euclidean Lebesgue and inherited hyperplane measures, explicit signed kernel coefficients, unit-mass ordinary smooth bumps, angular sign separation, finite-difference volume reversal, all weighted dilation comparisons and all ordinary centered-ball truncations, and final small common-scale strict reversal. The conventional Gaussian classification and dimension-one correction are also checked. Three established external theorem interfaces remain:

- `MZ.PolarData N`: ambient and equatorial spherical polar integration, finite surface measures and angular absolute-latitude density formulas (Zvavitch 2004 and 2005, and the coordinate-Jacobian derivation in the paper). Mathlib already verifies [`MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L138-L144), the polar decomposition of additive Haar measure; the exact full `PolarData` interface, including angular coordinate laws, is not derived from this in the reviewed development.
- `MZ.GeometryInputs N`: smooth positive-curvature symmetric approximation in the uniform radial metric (Schneider 1993, Theorem 3.3.1, pp. 158–160), small smooth even radial power perturbations (Zvavitch 2005, arXiv:math/0406406v1, Proposition 2 and proof, pp. 9–10), and the elementary preservation under positive similarity. These generic geometry inputs do not assert any sign or measure comparison.
- `MZ.GaussianOrdinary`: the ordinary Gaussian Busemann–Petty theorem (Zvavitch 2004) for 2≤n≤4, used at r=1 only for the affirmative direction.

The full result is graded B because these established theorem arguments remain explicit. No claim is made that the earlier polar decomposition alone formalizes the dilation problem. An independent AI reviewer checked the source question, all the mathematical arguments, exact applicability of the external inputs, and replayed all 15 modules. All 34 axiom reports involve only `propext`, `Classical.choice`, and `Quot.sound`. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order, writing build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Scalar Cylinder Bump Witness RadialIntegral GeometryBase CylinderGeom \
  Polar Angular VolumeComparison SectionComparison Result Gaussian Boundary Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
