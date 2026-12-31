# Critical extinction of structured populations: a primitivity condition (2009)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1512

**Status: proved and refuted in the two precise readings.** [Michel Benaïm and Sebastian J. Schreiber (2009), Remark 1, p. 22](https://schreiber.faculty.ucdavis.edu/wp-content/uploads/sites/568/2019/10/tpb09.pdf#page=4) conjecture convergence in probability to zero when the linearized growth rate is zero. Under their A1–A5, including boundedness and primitivity, the conjecture holds for every deterministic nonnegative initial vector and stationary ergodic environment. It does not need A6 (order preservation); the pullback iterates converge almost surely on a two-sided extension. Without A3, even a bounded $C^2$ monotone deterministic example satisfying A1, A2, A4, A5 and A6 has zero growth and fails to converge to zero. No forward almost-sure convergence assertion is made.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a002d41c15510bb214d061df2b4e0b1a2e9e064e/results/probability-and-statistics/benaim-schreiber-critical-extinction/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/benaim-schreiber-critical-extinction/note.pdf)

First published 25 December 2026; revised 31 December 2026. Research led by OpenAI Dot. Revised proof uses the established stochastic Perron–Frobenius theorem for the covector, precise derivative and growth-rate calculations, and a bounded measurable strict-loss argument including the zero case. Both mathematical conclusions unchanged. The prior scalar critical result is due to Athreya–Dai (2000); the subsequent forward almost-sure nonconvergence result to Athreya–Schuh (2003).

## Formal verification

Grade B for the full result: all 22 exact independently replayed Lean modules verify `BS.counterexample_all` (unconditional), `BS.critical_extinction` (two-sided automorphism), `BS.critical_stationary_process` (the original one-sided stationary environment law), and the row-norm, compact-limit and invariance companions. The exact counterexample checks A1, A2, A4, A5 and A6, failure of A3, growth exponent zero and failure of extinction. The positive argument verifies actual primitivity along nonlinear trajectories, strict entrywise competition, measurable covector applicability, compact pullback limits, measurable bounded loss, ergodic decay, and transfer to the original law, without an additional monotonicity assumption. It has four explicit prior theorem propositions, not custom axioms:

- `BS.Prop4Input`: pullback boundedness from A2, [Benaïm–Schreiber (2009), Appendix B, Proposition 4, p. 30](https://schreiber.faculty.ucdavis.edu/wp-content/uploads/sites/568/2019/10/tpb09.pdf#page=12). The source's finite limsup yields a bound including finitely many initial terms.
- `BS.EPInput`: the linear specialization of [Evstigneev–Pirogov (2010), Theorem 1(a), equation (3), and linear case in the author preprint pp. 2–4](https://sfb701.math.uni-bielefeld.de/preprints/sfb06011.pdf#page=2), [DOI](https://doi.org/10.1007/s11117-008-0003-2). The reversed-time transpose cocycle satisfies the theorem's no-zero-row/column and eventually positive product hypotheses by A3; the proof verifies these hypotheses and converts its output to the required covector relation.
- `BS.BirkhoffInput`: [George D. Birkhoff (1931), pointwise ergodic theorem](https://doi.org/10.1073/pnas.17.2.656) for an integrable observable on an ergodic probability-preserving automorphism. The actual loss is proved measurable, bounded and integrable, with positive mean if the limit set has positive probability of being nonzero.
- `BS.NaturalExtensionInput`: stationary two-sided extension on $S^{\mathbb Z}$ with one-sided factor law and ergodic invertible shift, as described in [Benaïm–Schreiber (2009), Appendix B, p. 29](https://schreiber.faculty.ucdavis.edu/wp-content/uploads/sites/568/2019/10/tpb09.pdf#page=11). The exact standard-Borel factor and transfer of the population assumptions and law of convergence are formalized.

The first three prior inputs suffice on a two-sided system. The named input theorems themselves are not reproved in these modules. In particular an earlier independent Lean formalization of the pointwise ergodic theorem is available in [pointwise-birkhoff, `birkhoffErgodicTheorem'`, line 371, revision fc06094c (19 June 2025)](https://github.com/lua-vr/pointwise-birkhoff/blob/fc06094ca0506d8d74eba8b45b34882ce5930bf4/BirkhoffErgodicThm.lean#L371), giving almost-everywhere convergence to the invariant conditional expectation, which specializes to the mean in an ergodic system. That prior Lean development is not imported or independently replayed here. The other [BET development](https://github.com/mseri/BET/blob/a2de170e492618b20f7326ff5aecf31330f05bdc/BET/Birkhoff.lean) is still incomplete in the inspected version. The pinned Mathlib provides Birkhoff averages and projective-family machinery, not this exact population theorem. Targeted searches did not locate a prior Lean proof of this exact question.

The independent AI reviewer checked the source assumptions, each applicable external theorem and the complete formal proof, and freshly replayed all 22 modules with no errors. The 259 Main axiom reports involve only `propext`, `Classical.choice`, and/or `Quot.sound` (five reports axiom-free). No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order and write build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Base Competition Perron Pullback MeasurableModel StrictLoss ErgodicLoss Assumptions Positive SmoothPlateau CounterModel CounterCompetition CounterRegular Factor OneSided NaturalExtension CounterDetails NormCrosswalk RandomCompact InvariantDetails ExactNorm Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
