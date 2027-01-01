import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Tent
noncomputable section
open Real
def Q (e u : ℝ) := u + e * min u (1-u)
def F (e x : ℝ) := max (x / (1+e)) ((x-e)/(1-e))
lemma left {e u : ℝ} (hu : u ≤ 1/2) : Q e u = (1+e)*u := by
  unfold Q; rw [min_eq_left (by linarith)]; ring
lemma right {e u : ℝ} (hu : 1/2 ≤ u) : Q e u = e+(1-e)*u := by
  unfold Q; rw [min_eq_right (by linarith)]; ring
lemma inv {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) (u : ℝ) : F e (Q e u) = u := by
  have hp : 0 < 1+e := by linarith
  have hn : 0 < 1-e := by linarith
  unfold F
  rcases le_total u (1/2) with h|h
  · rw [left h, mul_div_cancel_left₀ _ hp.ne', max_eq_left]
    apply (div_le_iff₀ hn).mpr
    nlinarith
  · rw [right h, add_sub_cancel_left, mul_div_cancel_left₀ _ hn.ne', max_eq_right]
    apply (div_le_iff₀ hp).mpr
    nlinarith
lemma close {e u : ℝ} (he : 0 < e) (hu : 0 < u) (hv : u ≤ 1) :
    0 ≤ log (Q e u) - log u ∧ log (Q e u) - log u ≤ e := by
  have h : u ≤ Q e u := le_add_of_nonneg_right
    (mul_nonneg he.le (le_min hu.le (sub_nonneg.mpr hv)))
  have hp := hu.trans_le h
  refine ⟨sub_nonneg.mpr (log_le_log hu h),?_⟩
  rw [← log_div hp.ne' hu.ne']
  apply (log_le_sub_one_of_pos (div_pos hp hu)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hu]
  unfold Q
  linarith [mul_le_mul_of_nonneg_left (min_le_left u (1-u)) he.le]
lemma kink {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) :
    ∃ a b : ℝ, 0 < a ∧ a < 1/2 ∧ 1/2 < b ∧ b < 1 ∧
      Q e a + Q e b = 2 * Q e (1/2) ∧
      2 * log (F e (Q e (1/2))) < log (F e (Q e a)) + log (F e (Q e b)) := by
  let a := 1/2 - (1-e)*e/2
  let b := 1/2 + (1+e)*e/2
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hb : b < 1 := by dsimp [b]; nlinarith
  have hl : a < 1/2 := by dsimp [a]; nlinarith
  have hr : 1/2 < b := by dsimp [b]; nlinarith
  refine ⟨a,b,ha,hl,hr,hb,?_,?_⟩
  · rw [left hl.le,right hr.le,left le_rfl]; dsimp [a,b]; ring
  · have hp : 0 < b := by linarith
    have h : (1/2:ℝ)*(1/2) < a*b := by
      have eq : a*b = (1/2:ℝ)*(1/2) + e^2/4 + e^4/4 := by dsimp [a,b]; ring
      rw [eq]; have : 0 < e^2/4 + e^4/4 := by positivity
      linarith
    simp only [inv he hs]
    rw [two_mul, ← log_mul (by norm_num : (1/2:ℝ) ≠ 0) (by norm_num : (1/2:ℝ) ≠ 0),
        ← log_mul ha.ne' hp.ne']
    exact log_lt_log (by norm_num) h
end
end Tent
