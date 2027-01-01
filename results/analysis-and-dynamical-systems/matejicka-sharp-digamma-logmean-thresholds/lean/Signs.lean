import Tangent
import Ratio
open Set
namespace Matejicka
noncomputable section

theorem D_small_shape (P : Known) {c s h : ℝ} (hc : J c=0)
    (hneg : ∀ x:ℝ, 0 < x → x < c → J x < 0) (hh : 0 < h)
    (hb : Real.exp (s+h+h) ≤ c) :
    D (Real.exp s) (Real.exp (s+h+h)) < 0 := by
  have H := increments_le P hh.le (q:=Real.exp (-(2*h/3))) (s:=s)
    (fun t ht => H_small P hc hneg hh.le
      ((Real.exp_le_exp.mpr (by linarith [ht.2])).trans hb))
  have hd : 0 < F (s+h)-F s := sub_pos.mpr (F_strict P (by linarith))
  have ht := mul_lt_mul_of_pos_right (T_lower hh) hd
  rw [D_shape s h hh]
  exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (den_pos hh)) (by linarith)

theorem D_large_shape (P : Known) {c s h : ℝ} (hc : J c=0)
    (hpos : ∀ x:ℝ, c < x → 0 < J x) (hh : 0 < h)
    (ha : c ≤ Real.exp s) : 0 < D (Real.exp s) (Real.exp (s+h+h)) := by
  have H := increments_ge P hh.le (q:=(1+2*Real.exp (-h))/3) (s:=s)
    (fun t ht => H_large P hc hpos hh
      (ha.trans (Real.exp_le_exp.mpr ht.1)))
  have hd : 0 < F (s+h)-F s := sub_pos.mpr (F_strict P (by linarith))
  have ht := mul_lt_mul_of_pos_right (T_upper hh) hd
  rw [D_shape s h hh]
  exact mul_pos (mul_pos (by positivity) (den_pos hh)) (by linarith)

lemma log_coordinates {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (s h : ℝ), 0 < h ∧ a=Real.exp s ∧ b=Real.exp (s+h+h) := by
  let s:=Real.log a
  let h:=(Real.log b-Real.log a)/2
  have hb : 0 < b := ha.trans hab
  have H := Real.log_lt_log ha hab
  refine ⟨s,h,by dsimp [h]; linarith,(Real.exp_log ha).symm,?_⟩
  have he : s+h+h=Real.log b := by unfold s h; ring
  rw [he,Real.exp_log hb]

theorem lower_sign (P : Known) {c : ℝ} (hc0 : 0 < c) (hc : J c=0)
    (hneg : ∀ x:ℝ, 0 < x → x < c → J x < 0) : LowerCutoff c := by
  refine ⟨hc0,?_⟩
  intro a b ha hab hbc
  obtain ⟨s,h,hh,ea,eb⟩:=log_coordinates ha hab
  rw [eb] at hbc
  rw [ea,eb]
  exact D_small_shape P hc hneg hh hbc

theorem upper_sign (P : Known) {c : ℝ} (hc0 : 0 < c) (hc : J c=0)
    (hpos : ∀ x:ℝ, c < x → 0 < J x) : UpperCutoff c := by
  refine ⟨hc0,?_⟩
  intro a b hca hab
  obtain ⟨s,h,hh,ea,eb⟩:=log_coordinates (hc0.trans_le hca) hab
  rw [ea] at hca
  rw [ea,eb]
  exact D_large_shape P hc hpos hh hca

end
end Matejicka
