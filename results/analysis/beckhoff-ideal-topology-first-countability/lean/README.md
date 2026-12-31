# Lean formalization of Note 1813

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Algebra, IdealTopology, CompactAvoid, Seminorms, Projections, Quotient, Weak, Oblique, Exclusion, Baire, Concrete, Ball, BallMetric, JetPoly, JetClosure, GenSeparable, UniformModel, QuotientSeminorm, Affine, LocalDetails, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

Main in namespace Beckhoff verifies:

- `beckhoff_square_zero`: both ideal-space topologies fail first and second countability on the actual square-zero extension of complex ℓ²(N).
- `beckhoff_local`: the corresponding relative/local failures at the zero ideal.
- `beckhoff_trace`, `beckhoff_trace_C`: for each set of unit Hilbert directions, exact equivalence between compact phase invariance and exclusion by a neighborhood of zero in the respective topology.
- `beckhoff_uniform_algebra`: actual compact metrizable dual-ball model, separable unital uniform algebra, evaluation separation and the asserted countability failures. Explicit affine section and quotient verified in Affine.lean, with `quotient_trace_converse` in LocalDetails.lean for a bounded complex-linear right inverse.

Two precise ordinary established premises are explicit: `WeakSubseq Hilbert` (Weak.lean), weakly convergent subsequence of unit vectors with limit norm at most one, from Banach reflexivity ([Brezis, Theorem 3.18](https://mate.unipv.it/giulio/linkedmaterial/af/Brezis.pdf#page=84)); and `CauchyCoeff` (JetPoly.lean), unit-disk bound on every polynomial coefficient ([Siu, Lecture 9, p. 4](https://people.math.harvard.edu/~siu/math113/9_some_theorems_as_consequences_of_cauchy_integral_formula_and_power_series_expansion.pdf#page=4)). Only the uniform-algebra construction uses the second. The actual ideal-space convergence, local compactness contradiction and bounded onto jet map are checked, not assumed. This is grade B, not A.

The pinned Mathlib contains prior ingredient proofs: [WeakDual.isSeqCompact_closedBall](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Module/WeakDual.lean#L370), [InnerProductSpace.toDual](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Dual.lean#L135), [Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Liouville.lean#L44). No checked bridge from these to the two supplied premises is claimed here; they are not an earlier proof of the complete ideal-space theorem.
