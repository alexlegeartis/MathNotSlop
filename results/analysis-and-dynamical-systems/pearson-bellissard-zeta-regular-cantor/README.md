# Zeta-Regular Cantor Sets with Zero Hausdorff Dimension and Prescribed Connes Measure (2008/2009)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1313

**Status: Both questions answered.** John Pearson and Jean Bellissard ask whether zeta-regularity forces equality of Hausdorff and upper box dimensions and under what conditions the natural measure is normalized Hausdorff measure, in [Section 10 of their February 2008 preprint, p. 29](https://arxiv.org/pdf/0802.1336v1#page=29) and the [2009 journal version, p. 476](https://ems.press/content/serial-article-files/30458#page=30). For every $s>0$ and every Borel probability on binary Cantor space, the construction gives Hausdorff dimension zero, upper box dimension $s$, full spectral zeta function $2\zeta_{\mathrm R}(z/s)$ in its convergence half-plane, and the prescribed Connes measure. The exact cylinder-density criterion applies classical density comparisons; a residue bound simplifies it in spaces of bounded branching. No optimality claim for the domination constant is made.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9601d420a9c1a5ca80e32af0c2cb9e9474a3273a/results/analysis-and-dynamical-systems/pearson-bellissard-zeta-regular-cantor/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis-and-dynamical-systems/pearson-bellissard-zeta-regular-cantor/note.pdf) · [Citation](CITATION.bib)

First published 24 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

## Formal verification

The 27 Lean modules check `PB.original_dimension_counterexample`, `PB.prescribed_measure`, `PB.original_density_question`, `PB.bounded_branching_domination` and `PB.bounded_branching_criterion`. They establish the sparse rank bijection, actual regular compact ultrametric, cylinder diameters, zero Hausdorff dimension, complex absolute convergence abscissa and series equality, real positive residue, convergence for every diameter choice and continuous complex function, exact cylinder-density identity and criterion, and domination and simplified criterion. Four established theorem inputs are explicit:

- `PB.BinaryBoxTheoremInput`, the bounded-binary case of Pearson–Bellissard, Theorem 2, p. 451, with §6.3, pp. 460–461.
- `PB.VaradarajanInput`, V. S. Varadarajan, [*On the Convergence of Sample Probability Distributions* (1958)](https://www.jstor.org/stable/25048365), pp. 23–26, only for the arbitrary prescribed-measure strengthening. The original dimension counterexample uses a constant sample sequence.
- `PB.MichonInput`, the source's reduced weighted-tree cylinder structure, Propositions 3 and 6, pp. 455–456.
- `PB.BranchCountingInput`, the subtree splitting and finite cover-count bound of Pearson–Bellissard, §6.3, pp. 460–461.

The real zeta residue is proved within the modules, rather than supplied as a fifth theorem. The grade is B. The illustrative two-branch construction in Section 5 has only scalar series, entropy-dependent residue and unequal-ratio verification (`PB.binary_entropy_residue`, `PB.unequal_half`, `PB.explicit_entropy_gap`); the glued metric, its dimension, and its measures are not formally verified. No analytic continuation beyond the convergence half-plane is claimed as verified. An independent AI reviewer checked the source question, established theorem inputs and revised proof, and freshly replayed all 27 modules. All eight final axiom reports involve only `propext`, `Classical.choice`, and `Quot.sound`. No human expert review is claimed.

Earlier formalized ingredients: Mathlib's [Hausdorff measure comparison](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L541-L563), used here, and [Riemann zeta residue theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L242-L251); the latter is replaced here by a direct real calculation. The Tau Ceti contributors' [conditional iid empirical convergence theorem](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/Probability/Exchangeability/ConditionallyIID/WeakConvergence.lean) includes the iid probability case needed for the empirical input. This earlier result is not imported; grade B retains the explicit input. No earlier formalization of the full two questions was found.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order, writing build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in RankCore RankMatch RankMetric RankHausdorff AbelBridge Dirichlet Sparse Empirical RankZeta Residue ComplexTrace DensityBase DensityHigh DensityLow Level Null Criterion Bands Identity Original Domination BranchCount BranchTrace CountResidue BoundedCompanion Entropy Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
