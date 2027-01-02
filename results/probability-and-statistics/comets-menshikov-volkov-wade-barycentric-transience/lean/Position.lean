import Admissible
open MeasureTheory Filter Finset
namespace CMVW
noncomputable section
def transition (x g : ℝ) : Measure ℝ :=
  ν.map (fun i => x + step (x-g) i)
instance transition_prob (x g : ℝ) : IsProbabilityMeasure (transition x g) :=
  Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
lemma position_eval (x g : ℝ) (A : Set ℝ) (ha : MeasurableSet A) :
    (transition x g).real A =
      avg (fun i => A.indicator (1 : ℝ → ℝ) (x + step (x-g) i)) := by
  let r := fun i => x + step (x-g) i
  have h : Measurable r := measurable_of_finite _
  have hi : Integrable (fun i => A.indicator (1 : ℝ → ℝ) (r i)) ν := by
    apply Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable 1
    filter_upwards with i
    by_cases t : r i ∈ A <;> simp [t]
  change (ν.map r).real A = avg (fun i => A.indicator (1 : ℝ → ℝ) (r i))
  have hf : AEStronglyMeasurable (A.indicator (1 : ℝ → ℝ)) (ν.map r) :=
    (measurable_const.indicator ha).aestronglyMeasurable
  rw [← integral_indicator_one ha,integral_map h.aemeasurable hf,integral_fintype hi]
  unfold avg
  simp only [measureReal_def,ν_singleton,smul_eq_mul,← Finset.mul_sum]
  norm_num <;> ring
lemma transition_meas (A : Set ℝ) (ha : MeasurableSet A) :
    Measurable (fun p : ℝ × ℝ => (transition p.1 p.2).real A) := by
  simp_rw [position_eval _ _ A ha]
  unfold avg
  refine (Finset.measurable_fun_sum _ (fun i _ => ?_)).div_const _
  exact (measurable_const.indicator ha).comp
    (measurable_fst.add (step_meas (measurable_fst.sub measurable_snd) measurable_const))
lemma hist_position (n : ℕ) (A : Set ℝ) (ha : MeasurableSet A) :
    μ[(fun ω => A.indicator (1 : ℝ → ℝ) (X ω (n+1))) | history n] =ᵐ[μ]
      fun ω => (transition (X ω n) (G ω n)).real A := by
  let f : Fin 4 → Ω → ℝ := fun i ω =>
    A.indicator (1 : ℝ → ℝ) (X ω n + step (Y ω n) i)
  have h (i) : Measurable[history n] (f i) :=
    (measurable_const.indicator ha).comp
      ((history_X le_rfl).add (@step_meas Ω (history n) _ _ (history_Y n) measurable_const))
  have hi (i) : Integrable (f i) μ := by
    apply integrable_bounded ((h i).mono (history.le n) le_rfl) 1
    intro ω
    by_cases e : X ω n + step (Y ω n) i ∈ A <;> simp [f,e]
  simp_rw [position_eval _ _ A ha,← Y_eq]
  exact hist_avg n f h hi
end
end CMVW
