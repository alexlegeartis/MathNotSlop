# The Gromov–Hausdorff Space of Finite Metric Spaces (2007)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 906

[Original question: Banakh, Cauty and Zarichnyi, Question 1063 (2007)](https://doi.org/10.1016/B978-044452208-5/50056-9). The space of isometry classes of all nonempty finite metric spaces with the Gromov–Hausdorff topology is homeomorphic to the finite-support subspace of real Hilbert space, with its norm topology. The proof uses local contractions and relative metric-marker embeddings. This answers Question 1063, not the neighboring ambient-space or pair questions.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/78b7e24ef93697fadc2a8682b8f82d8d65c9e4bf/results/analysis-and-dynamical-systems/bcz-finite-gromov-hausdorff-sigma/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis-and-dynamical-systems/bcz-finite-gromov-hausdorff-sigma/note.pdf)

First published 23 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

## Formal verification

The 25 Lean modules verify the complete theorem with the explicit established topological inputs Haver's ANR theorem (`BCZ.HaverPrior`) and Mogilski's recognition criterion (`BCZ.MogilskiPrior`). The formal metric is constructed as the zero-distance quotient of nonempty finite pseudometric arrays with half the minimum correspondence distortion. The actual metric-space identification uses the classical GH correspondence identity (Ishiki v6, Theorem 2.3); finite-dimensional compacta use the equivalent finite-cube characterization. Uniqueness of a standard model is also proved formally. The principal declarations are `BCZ.bcz_question1063` and `BCZ.bcz_question1063_standard_model`. The explicit additional theorem arguments are not global axioms. An independent AI reviewer replayed all 25 modules and checked the 16 axiom reports, each standard-only (`propext`, `Classical.choice`, `Quot.sound`), and the correspondence of the refined proof to the original question. No human expert review is claimed.

Earlier formalization of the ambient Gromov–Hausdorff metric by [Gouëzel (2021)](https://arxiv.org/abs/2108.13660v1) is available in [Mathlib's GromovHausdorff.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/MetricSpace/GromovHausdorff.lean). It does not contain this homeomorphism of the finite subspace.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. The following replay keeps compiled files out of the source directory and finishes with the top-level theorem and axiom audit in `Main.lean`.

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in FiniteMetric Correspondence GH Labels Fiber Allowance Contract Operations \
         Marker Cliques Packing Active MarkerFamily PaintContinuity Triple StrongZ \
         Strata Relative Recover Universal Orbit Recognition Retract Model Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
