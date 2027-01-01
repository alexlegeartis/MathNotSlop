import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace GreenVariation
/-- No sign assumption on the second variation or either energy. -/
lemma decrease {I J : ℝ} (S : ℝ) (h : J < I) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      I + 2*t*(J-I) + t^2*(S-2*J+I) < I := by
  let d := I-J
  let c := S-2*J+I
  have hd : 0 < d := sub_pos.mpr h
  let t := d/(d+|c|+1)
  have he : 0 < d+|c|+1 := by positivity
  have ht : 0 < t := div_pos hd he
  have hu : t < 1 := (div_lt_one he).2 (by linarith [abs_nonneg c])
  have eq : t * (d+|c|+1) = d := div_mul_cancel₀ _ he.ne'
  have tc : t*c < d := by
    have H := mul_lt_mul_of_pos_left (show c < d+|c|+1 by linarith [le_abs_self c]) ht
    exact H.trans_eq eq
  refine ⟨t,ht,hu,?_⟩
  have B := mul_lt_mul_of_pos_left tc ht
  unfold c d at B
  nlinarith only [B, mul_pos ht (sub_pos.mpr h)]

lemma equilibrium {I J S : ℝ}
    (minimal : ∀ t : ℝ, 0 < t → t < 1 →
      I ≤ (1-t)^2*I + 2*t*(1-t)*J + t^2*S) : I ≤ J := by
  by_contra! h
  obtain ⟨t,ht,hu,hv⟩ := decrease S h
  linarith only [minimal t ht hu,hv]
end GreenVariation
