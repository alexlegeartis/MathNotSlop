# Sharp sectional ratios at Minkowski symmetry points: the Belloni–Freund conjecture (2005)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1846

**Status: Refuted.** Remark 2 of Alexandre Belloni and Robert M. Freund, first verified in their [September 2005 manuscript, p. 10](https://mitsloan.mit.edu/shared/ods/documents?PublicationDocumentID=9657#page=10) and the [2008 journal article, p. 67](https://people.duke.edu/~abn5/Symmetry.pdf#page=11), conjectures a rooted parallel-section volume ratio of at least $2/3$ at every Minkowski symmetry point. A rational nine-dimensional convex polytope with a unique symmetry point refutes this. For each prescribed $\alpha\in(0,1]$ the infimum over varying dimensions is $2\alpha/(1+\alpha)$, even with uniqueness. The prior lower bound is Belloni–Freund's Theorem 3, not new. No fixed-dimensional optimum is claimed. The separate ellipsoidal-rounding results of Brandenberg–González Merino–Grundbacher and Xiong–Freund are distinct and credited.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9ac55ad708fe39afcaa979d302d00eb470a54b9e/results/geometry/belloni-freund-symmetry-point-sectional-ratio/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/belloni-freund-symmetry-point-sectional-ratio/note.pdf)

First published 26 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

The earlier reflected-simplex anchor has been replaced by a slab polytope. The earlier unqualified projection assertion for the coupling parameter $\varepsilon>1$ was false; using $e=\min(\varepsilon,1)$ repairs the proof while preserving its full existential scope. The rational nine-dimensional example is a replacement witness. The theorem's conclusions have not changed.

## Formal verification

The exact sixteen Lean modules check `BF.belloni_freund_remark2_false`, the rational witness, `BF.prescribed_section_family`, `BF.prescribed_rational_section_family`, `BF.source_universal_inf`, the actual maximum and chart invariance in every direction without additional theorem premises. They also verify the exact contraction of the uncapped body's projections for $\varepsilon>1$. The complete note has grade B because `BF.full_prescribed_symmetry_infimum` and `BF.source_α_one` use the established published theorem `BF.BelloniFreundThm3` as the sole explicit external theorem argument, cited at [Theorem 3, Eq. (11), p. 66](https://people.duke.edu/~abn5/Symmetry.pdf#page=10). This is only the lower bound. It is not assumed for the counterexample, upper family, or universal zero infimum. The formal witness has the modified slab anchor; no formalization of the old reflected-simplex witness is claimed.

Mathlib's earlier [linear change of variables](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L317-L324) and [measure scaling](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L377-L383) are used as established formalized ingredients. No earlier formalization of the full question or of the exact lower bound was located. An independent AI reviewer checked the source question, the single classical input, exact scope and mathematical arguments, and freshly replayed all sixteen modules. All 53 axiom reports involve only `propext`, `Classical.choice` and `Quot.sound`. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order, writing build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Core Anchor Pyramid Coupling Limit SectionBase SectionUpper Sharp SymGeneral Directions ChartInvariant Maximum Correction Scope VectorScope Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
