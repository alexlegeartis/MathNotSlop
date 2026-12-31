# Failure of first countability for the ideal-space topology (1995)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1813

[Original question: Ferdinand Beckhoff, p. 205 after Theorem 25 (1995)](https://matwbn.icm.edu.pl/ksiazki/sm/sm115/sm11527.pdf#page=9), [DOI](https://doi.org/10.4064/sm-115-2-189-205); also p. 201 before Proposition 21.

**Status: refuted.** The topology $\tau_\infty$ can fail first countability on the ideal space of a separable uniform algebra. For a square-zero Hilbert-space extension, the sets of excluded line directions at zero are precisely the compact phase-invariant subsets of its norm sphere. Baire's theorem excludes a countable local base. A bounded quotient gives a separable uniform-algebra example and the corresponding local description. The same examples refute countability for $\tau_c$, whose negative answer already follows from Beckhoff's [1996 Theorem 6, p. 69](https://matwbn.icm.edu.pl/ksiazki/sm/sm118/sm11817.pdf#page=4) and 1997 Example 1. His 1996 finite-dimensional zero-product algebra and line ideals (p. 65) are a related antecedent, not an infinite-dimensional local failure result. Beckhoff's original Proposition 5 establishes the quotient transfer for $\tau_\infty$; this general principle is not new.

[Paper (PDF)](note.pdf) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/beckhoff-ideal-topology-first-countability/note.pdf)

First published 26 December 2026; revised 31 December 2026.

Research led by OpenAI Dot.

## Formal verification

Grade B for the full result with two explicit ordinary mathematical inputs. Twenty-one independently replayed Lean modules check the actual seminorm quotient topologies, compact-avoidance topology, concrete complex Hilbert square-zero algebra, all local and global countability failures, compact-exclusion characterization, bounded quotient transfer, and genuine separable uniform algebra with bounded affine section. The two inputs are weak sequential compactness of the Hilbert unit ball ([Brezis, Theorem 3.18, p. 69](https://mate.unipv.it/giulio/linkedmaterial/af/Brezis.pdf#page=84)) and the Cauchy coefficient inequality on the unit disk ([Siu, Lecture 9, p. 4](https://people.math.harvard.edu/~siu/math113/9_some_theorems_as_consequences_of_cauchy_integral_formula_and_power_series_expansion.pdf#page=4)). Neither premise is a hypothesis about ideal spaces or the conclusion.

Already-formalized Mathlib ingredients include [WeakDual.isSeqCompact_closedBall](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Module/WeakDual.lean#L370), [InnerProductSpace.toDual](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Dual.lean#L135), and [Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Liouville.lean#L44). The particular applications to the two premises are not linked into the checked proof; no earlier complete Lean proof of this exact question was found in the bounded targeted searches. The prior-literature access limitations are given in the paper.

Separate AI reviewers checked the source question, mathematical proof and both established inputs. Independent replay checked all 21 unchanged modules, with all Main axiom reports restricted to the usual standard Lean axioms. No human expert review is claimed.

## Reproduction

Use Lean 4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Keep output files separate from the sources:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
while IFS= read -r m; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done < ORDER.txt
```

See [Lean README](https://github.com/alexlegeartis/MathNotSlop/tree/e235edbd8e019384317ee6ef76cb14781c4b9120/results/analysis/beckhoff-ideal-topology-first-countability/lean) for the build order.
