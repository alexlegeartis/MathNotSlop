# Failure of Product-Marginal Decoupling for Short-Range Dependent Binary Sequences (2007)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2329

**Status: Refuted.** Both proposed product-marginal comparisons in Aryeh (Leonid) Kontorovich's [2007 CMU thesis](https://www.academia.edu/3003469/Measure_Concentration_of_Strongly_Mixing_Processes_with_Applications), Conjecture 4.3.2 (p. 51) and Eq. (6.1) (p. 68), fail. Independent copies of one fixed full-support binary pair law have mixing norm 3/2 in all positive even dimensions. A nonnegative 1-Lipschitz function has expectation growing linearly under the dependent law but tending to zero under the product of its one-coordinate marginals; an event of dependent probability tending to one has product probability tending to zero. This disproves the lower side of the probability-ratio comparison for every positive universal constant. The upper side holds with constant 2. The independent-block observation was already in the thesis. One linked historical question family; no conclusion about concentration around the dependent expectation or the specialized inequalities (4.52) and (6.3).

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/25cba76252721b8243328325293b94f5bdbf5760/results/probability-and-statistics/kontorovich-product-marginal-decoupling-counterexamples/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/kontorovich-product-marginal-decoupling-counterexamples/note.pdf)

First published 29 December 2026; revised 31 December 2026. Research led by OpenAI Dot.

## Formal verification

The fourteen Lean modules verify the exact finite binary word laws, product marginals, positive conditional histories and suffix distributions, the total-variation coefficients and exact mixing norm, and the Hamming-Lipschitz threshold function. In particular `Kontorovich.quantitative_fin`, `Kontorovich.no_additive_conjecture`, `Kontorovich.no_probability_conjecture`, `Kontorovich.no_dimension_free_functions`, `Kontorovich.source_probability_upper` and `Kontorovich.source_indicator_cannot_refute` establish both refutations and the stated companions. The two fixed exponential estimates are proved by exact elementary comparisons and standard Mathlib exponential bounds; no external theorem arguments remain. The consistency of finite marginal laws is checked, not the construction of an infinite probability space.

The full result is graded A. An independent AI reviewer checked the source question, the finite-word representation and mathematical proof, and freshly replayed all fourteen modules. All 39 axiom reports involve only `propext`, `Classical.choice`, and `Quot.sound`.

The [Google DeepMind formal-papers-2023 archive](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2302.14150/Papers/arxiv_2302_14150/BernoulliDecoupling.lean) separately formalizes Bernoulli maximal inequalities for Kontorovich's [2023/2024 paper](https://arxiv.org/abs/2302.14150v3). These concern maxima or union probabilities under marginal/positive-covariance conditions, not the arbitrary-function and arbitrary-event comparisons of the 2007 thesis. They are not an external input to this formalization. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order, writing build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Base Condition Blocks Masks SourceModel MixLocal MixNorm Histories \
  Transport FinModel Consistency Tail Limits Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
