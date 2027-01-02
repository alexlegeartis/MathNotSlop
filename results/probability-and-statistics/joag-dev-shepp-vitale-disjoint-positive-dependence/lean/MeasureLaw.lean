import Core
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.Covariance
namespace Joag
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
/-- All subsets of this finite outcome space are measurable. -/
instance : MeasurableSpace Ω := ⊤
instance : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
def pmf : PMF Ω := PMF.ofFintype (fun x => (w x : ℝ≥0∞)*(11:ℝ≥0∞)⁻¹) (by
  rw [←Finset.sum_mul,←Nat.cast_sum,total]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
def P : Measure Ω := pmf.toMeasure
instance : IsProbabilityMeasure P := by unfold P; infer_instance
lemma pmf_real (x : Ω) : (pmf x).toReal = (w x : ℝ)/11 := by
  simp [pmf,PMF.ofFintype_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
lemma measurable_all {α : Type*} [MeasurableSpace α] (f : Ω → α) : Measurable f :=
  measurable_of_countable f
lemma integral_M (f : Ω → ℝ) : ∫ x, f x ∂P = M f/11 := by
  unfold P
  rw [PMF.integral_eq_sum]
  simp only [pmf_real,smul_eq_mul,M,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  ring
lemma square_integrable (f : Ω → ℝ) : MemLp f 2 P := by
  refine MemLp.of_bound (measurable_all f).aestronglyMeasurable (∑ x : Ω, ‖f x‖) ?_
  exact Filter.Eventually.of_forall fun x => Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x)
lemma actual_cov (f g : Ω → ℝ) : covariance f g P = C f g / 121 := by
  rw [covariance_eq_sub (square_integrable f) (square_integrable g)]
  change (∫ x, f x*g x ∂P) - (∫ x, f x ∂P)*(∫ x, g x ∂P) = _
  rw [integral_M,integral_M,integral_M]
  unfold C
  ring
/-- Probability of the event represented by a Boolean-valued function. -/
lemma event_prob (E : Ω → Bool) : P.real {x | E x = true} = (mass E : ℝ)/11 := by
  unfold Measure.real P
  rw [PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum]
  · simp only [Finset.sum_div, mass, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases h:E x <;> simp [Set.indicator,h,pmf_real]
  · intro x _
    by_cases h : E x = true
    · simp [Set.indicator,h,PMF.apply_ne_top]
    · simp [Set.indicator,h]
lemma event_joint (E F : Ω → Bool) : {x : Ω | E x = true ∧ F x = true} =
    {x | (E x && F x) = true} := by ext x; simp
end
end Joag
