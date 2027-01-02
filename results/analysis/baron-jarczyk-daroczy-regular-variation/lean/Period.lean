import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic
open Set
namespace PeriodSupport
lemma period_uc {f : ℝ → ℝ} (hp : Function.Periodic f 1) (hc : Continuous f) :
    UniformContinuous f := by
  have h := (isCompact_Icc (a:=(-1:ℝ)) (b:=2)).uniformContinuousOn_of_continuous hc.continuousOn
  refine Metric.uniformContinuous_iff.mpr ?_
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp h ε he
  refine ⟨min δ 1,lt_min hd zero_lt_one,?_⟩
  intro x y hxy
  have ha : 0 ≤ x-(⌊x⌋:ℝ) := sub_nonneg.mpr (Int.floor_le x)
  have hb := Int.lt_floor_add_one x
  have h1 := abs_lt.mp (show |x-y| < 1 by rw [← Real.dist_eq]; exact lt_of_lt_of_le hxy (min_le_right _ _))
  have hx : x-(⌊x⌋:ℝ) ∈ Icc (-1:ℝ) 2 := ⟨by linarith,by linarith⟩
  have hy : y-(⌊x⌋:ℝ) ∈ Icc (-1:ℝ) 2 := ⟨by linarith [h1.2],by linarith [h1.1]⟩
  have e (t : ℝ) : f (t-(⌊x⌋:ℝ)) = f t := by simpa using hp.sub_int_mul_eq (x:=t) ⌊x⌋
  rw [← e x,← e y]
  apply hδ _ hx _ hy
  rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq]
  exact lt_of_lt_of_le hxy (min_le_left _ _)
end PeriodSupport
