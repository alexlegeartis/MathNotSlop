import TwoEval

open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def dIntegrand (t : ℝ) : ℝ := if 0 < t then log (1+t)/t else 0
/-- The actual real dilogarithm Li₂(-y) for y≥0, by the integral
    DLMF 25.12.2. The harmless extension by zero for y≤0 is convenient
    for the one-sided endpoint. -/
def Dactual (y : ℝ) : ℝ := -(∫ t in (0:ℝ)..y, dIntegrand t)

theorem dIntegrand_meas : Measurable dIntegrand :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem dIntegrand_bounds (t : ℝ) : 0 ≤ dIntegrand t ∧ dIntegrand t ≤ 1 := by
  by_cases ht : 0 < t
  · rw [dIntegrand,if_pos ht]
    have hlog := Real.log_le_sub_one_of_pos (show 0<1+t by linarith)
    exact ⟨div_nonneg (Real.log_nonneg (by linarith)) ht.le,
      (div_le_iff₀ ht).2 (by linarith)⟩
  · simp [dIntegrand,ht]

theorem dIntegrand_interval (a b : ℝ) : IntervalIntegrable dIntegrand volume a b := by
  rw [intervalIntegrable_iff]
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (uIoc a b) volume :=
    intervalIntegrable_iff.1 (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a b)
  apply hi.mono'
  · exact dIntegrand_meas.aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_of_nonneg (dIntegrand_bounds t).1]
    exact (dIntegrand_bounds t).2

theorem dIntegrand_cont : ContinuousOn dIntegrand (Ioi 0) := by
  have hc : ContinuousOn (fun t : ℝ => log (1+t)/t) (Ioi 0) := by
    refine (continuousOn_log.comp (continuous_const.add continuous_id).continuousOn ?_).div
      continuous_id.continuousOn (fun t ht => ht.ne')
    intro t ht; exact (by have h : 0<t := ht; linarith : 0<1+t).ne'
  apply hc.congr
  intro t ht; simp [dIntegrand,show 0<t from ht]

theorem Dactual_cont : Continuous Dactual :=
  (intervalIntegral.continuous_primitive dIntegrand_interval 0).neg

theorem Dactual_zero : Dactual 0 = 0 := by simp [Dactual]

theorem Dactual_deriv (y : ℝ) (hy : 0 < y) : HasDerivAt Dactual (-log (1+y)/y) y := by
  have hd := intervalIntegral.integral_hasDerivAt_right (dIntegrand_interval 0 y)
    (dIntegrand_cont.stronglyMeasurableAtFilter isOpen_Ioi y hy)
    ((dIntegrand_cont y hy).continuousAt (Ioi_mem_nhds hy))
  have heq : Dactual = -(fun u => ∫ t in (0:ℝ)..u, dIntegrand t) := rfl
  have heq2 : -log (1+y)/y = -dIntegrand y := by simp [dIntegrand,hy,neg_div]
  rw [heq,heq2]
  exact hd.neg

/-- Only the classical special value remains external: DLMF 25.12.2
    identifies this integral with Li₂(-1), and 25.12.4 at z=-1 gives
    twice that value equal to -π²/6. -/
def DilogSpecialValue : Prop := Dactual 1 = -π^2/12

theorem Dactual_facts (P : DilogSpecialValue) : DilogFacts Dactual :=
  ⟨Dactual_deriv,Dactual_cont.continuousAt,Dactual_zero,P⟩

end
end Strauch
