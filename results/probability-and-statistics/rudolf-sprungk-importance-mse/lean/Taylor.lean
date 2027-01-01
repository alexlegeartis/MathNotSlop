import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace RS
lemma denom_lower (q δ : ℝ) (hl : -q ≤ δ) (hu : δ ≤ 1-q) :
    min q (1-q) ≤ 2*(q*(1-q))+(1-2*q)*δ := by
  rcases le_total q (1-q) with h|h
  · rw [min_eq_left h]; nlinarith [mul_nonneg (show 0 ≤ 1-2*q by linarith) (show 0 ≤ δ+q by linarith)]
  · rw [min_eq_right h]; nlinarith [mul_nonneg (show 0 ≤ 2*q-1 by linarith) (show 0 ≤ 1-q-δ by linarith)]

theorem taylor_bound (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    let v := q*(1-q)
    let s := 1-2*q
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, -q ≤ δ → δ ≤ 1-q →
      |δ^2/(2*v+s*δ)^2 - (δ^2/(4*v^2)-s*δ^3/(4*v^3)+3*s^2*δ^4/(16*v^4))| ≤ C*|δ|^5 := by
  let v := q*(1-q)
  let s := 1-2*q
  let m := min q (1-q)
  have hv : 0 < v := mul_pos hq (sub_pos.mpr hq')
  have hm : 0 < m := lt_min hq (sub_pos.mpr hq')
  refine ⟨|s|^3*(|8*v|+|3*s|)/(16*v^4*m^2), by positivity, ?_⟩
  intro δ hl hu
  have hd : m ≤ 2*v+s*δ := denom_lower q δ hl hu
  have hp := hm.trans_le hd
  have ht : |δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |8*v+3*s*δ| ≤ |8*v|+|3*s| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  have he : δ^2/(2*v+s*δ)^2 - (δ^2/(4*v^2)-s*δ^3/(4*v^3)+3*s^2*δ^4/(16*v^4)) =
      -(s^3*(8*v+3*s*δ)/(16*v^4*(2*v+s*δ)^2))*δ^5 := by
    let D := 2*v+s*δ
    have hD : D≠0 := hp.ne'
    change δ^2/D^2-(δ^2/(4*v^2)-s*δ^3/(4*v^3)+3*s^2*δ^4/(16*v^4))=
      -(s^3*(8*v+3*s*δ)/(16*v^4*D^2))*δ^5
    field_simp [hv.ne',hD]
    dsimp [D]
    ring
  rw [he, abs_mul, abs_neg, abs_div, abs_mul, abs_pow, abs_pow,
    abs_of_pos (show 0 < 16*v^4*(2*v+s*δ)^2 by positivity)]
  exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hd 2) (by positivity)))
    (by positivity)
end RS
