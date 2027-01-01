import Argmax
import Base
import BoundaryScore
import Coeff
import Curvature
import Direction
import Fisher
import GammaTwo
import GapScale
import Gibbs
import IdentifyRates
import Projection
import Series
import Derivatives
import Sorted
import Tangent
import Truncated
import Kernel
import Bounds
import Continuity
import Envelope
import Law
import Slow
import Consistency
import TwoStage
import Stats
import Information
import BoundaryInput
import TwoLocal
import TieCriterion
import HessLocal
import ProjectionApply
import TieEventual
import Limits

namespace BKV

/-- Literal equivalence with every ordered positive finite rate vector. -/
noncomputable def encodeRates {k : ℕ} (a : Fin (k+1) → ℝ) : Param k :=
  (a 0, fun j => (a j.succ)⁻¹)

theorem encode_finite {k : ℕ} {a : Fin (k+1) → ℝ}
    (ha : ∀ i, 0<a i) (hm : Monotone a) : FiniteRates (encodeRates a) := by
  refine ⟨⟨ha 0,?_,?_⟩,fun i=>inv_pos.mpr (ha i.succ)⟩
  · intro i j hij
    change (a j.succ)⁻¹≤(a i.succ)⁻¹
    exact (inv_le_inv₀ (ha j.succ) (ha i.succ)).2 (hm (by simpa using hij))
  · intro i
    change 0≤(a i.succ)⁻¹ ∧ a 0*(a i.succ)⁻¹≤1
    refine ⟨(inv_pos.mpr (ha i.succ)).le,?_⟩
    exact (mul_le_mul_of_nonneg_right (hm (Fin.zero_le i.succ)) (inv_pos.mpr (ha i.succ)).le).trans_eq
      (mul_inv_cancel₀ (ha i.succ).ne')

theorem literal_rates {k : ℕ} (a : Fin (k+1) → ℝ) : rates (encodeRates a)=a := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [rates,encodeRates]

theorem finite_rates_sorted {k : ℕ} {p : Param k} (hp : FiniteRates p) :
    (∀ i, 0<rates p i) ∧ Monotone (rates p) := by
  have H (i : Fin (k+1)) : 0<reciprocals p i := by
    refine Fin.cases ?_ (fun j=>?_) i
    · exact inv_pos.mpr hp.1.1
    · exact hp.2 _
  have E (i : Fin (k+1)) : rates p i=(reciprocals p i)⁻¹ := by
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [rates,reciprocals]
  refine ⟨fun i=>?_,?_⟩
  · rw [E]; exact inv_pos.mpr (H i)
  · intro i j hij
    rw [E,E]
    exact (inv_le_inv₀ (H i) (H j)).2 (reciprocals_anti hp.1 hij)

end BKV

#check BKV.encode_finite
#print axioms BKV.encode_finite
#check BKV.literal_rates
#print axioms BKV.literal_rates
#check BKV.finite_rates_sorted
#print axioms BKV.finite_rates_sorted
#check BKV.unrestricted_mle
#print axioms BKV.unrestricted_mle
#check BKV.global_selection_rates
#print axioms BKV.global_selection_rates
#check BKV.local_gap
#print axioms BKV.local_gap
#check BKV.score_moments
#print axioms BKV.score_moments
#check BKV.hessian_moment
#print axioms BKV.hessian_moment
#check BKV.local_eventual_curvature
#print axioms BKV.local_eventual_curvature
#check BKV.projection_error
#print axioms BKV.projection_error
#check BKV.tie_criterion
#print axioms BKV.tie_criterion
#check BKV.eventual_ties
#print axioms BKV.eventual_ties
#check BKV.gap_limit
#print axioms BKV.gap_limit
#check BKV.tie_probability
#print axioms BKV.tie_probability
