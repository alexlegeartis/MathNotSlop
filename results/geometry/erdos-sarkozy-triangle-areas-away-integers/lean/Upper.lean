import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace AreaScale
lemma upper_exponent {ε : ℝ} (he : 0<ε) :
    ∃ η : ℝ, 0<η ∧ η<7/6 ∧ (12/7+ε)*(7/6-η) = 2 := by
  refine ⟨7/6-2/(12/7+ε),?_,?_,?_⟩
  · apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<12/7+ε)]
    linarith
  · exact sub_lt_self _ (by positivity)
  · rw [sub_sub_cancel,mul_div_cancel₀ _ (by positivity)]
lemma upper_transfer {N t e C a b : ℝ} (hn : 0<N) (ht : 0<t) (he : 0<e)
    (hc : 0<C) (ha : 0<a) (hab : a*b=2)
    (h : e/(4*N^2) ≤ C*t^(-a)) :
    t ≤ (4*C/e)^(1/a:ℝ)*N^b := by
  have H : t^a ≤ 4*C/e*N^2 := by
    rw [Real.rpow_neg ht.le] at h
    have hta : 0<t^a := Real.rpow_pos_of_pos ht _
    field_simp at h ⊢
    nlinarith
  apply (Real.rpow_le_rpow_iff ht.le (by positivity) ha).mp
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul (by positivity),
    ←Real.rpow_mul hn.le,one_div,inv_mul_cancel₀ ha.ne',Real.rpow_one,
    mul_comm b a,hab,Real.rpow_two]
  exact H
end AreaScale
