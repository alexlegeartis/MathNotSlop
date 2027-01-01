import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace BKV
noncomputable section
def obj (g x y v w : ℝ) :=
  v*x + w*y - (2/g^2*v^2 - 4/g^3*v*w + 7/(3*g^4)*w^2)/2
def wStar (g x y : ℝ) := max 0 (3*g^4*(y+x/g))
def vStar (g x y : ℝ) := g^2*x/2 + wStar g x y/g
lemma projection_gap {g : ℝ} (hg : 0 < g) (x y v w : ℝ) (hw : 0 ≤ w) :
    (v-w/g-g^2*x/2)^2/g^2 + (w-wStar g x y)^2/(6*g^4) ≤
      obj g x y (vStar g x y) (wStar g x y) - obj g x y v w := by
  have H : 0 ≤ (wStar g x y - 3*g^4*(y+x/g)) * (w - wStar g x y) := by
    unfold wStar
    rcases le_total 0 (3*g^4*(y+x/g)) with h|h
    · rw [max_eq_right h,sub_self,zero_mul] <;> exact le_rfl
    · rw [max_eq_left h,sub_zero]
      exact mul_nonneg (sub_nonneg.mpr h) hw
  have E : obj g x y (vStar g x y) (wStar g x y) - obj g x y v w =
      (v-w/g-g^2*x/2)^2/g^2 + (w-wStar g x y)^2/(6*g^4) +
      (wStar g x y - 3*g^4*(y+x/g)) * (w - wStar g x y)/(3*g^4) := by
    unfold obj vStar
    field_simp
    <;> ring
  rw [E]
  exact le_add_of_nonneg_right (div_nonneg H (by positivity))

lemma tie_score {m : ℝ} (hm : 0 < m) (m2 : ℝ) :
    -1/(2/m)^2 + m2/6 ≤ 0 ↔ m2 ≤ 3/2*m^2 := by
  rw [div_pow,div_div_eq_mul_div]
  constructor <;> intro H <;> linarith
end
end BKV
