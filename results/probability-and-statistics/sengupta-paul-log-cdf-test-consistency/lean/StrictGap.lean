import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Tent
open Real
lemma log_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b/(a+b) ≤ log (a+b)-log a ∧ log (a+b)-log a ≤ b/a := by
  have hs := add_pos ha hb
  have h := log_le_sub_one_of_pos (div_pos ha hs)
  have k := log_le_sub_one_of_pos (div_pos hs ha)
  rw [log_div ha.ne' hs.ne'] at h
  rw [log_div hs.ne' ha.ne'] at k
  constructor
  · have e : b/(a+b) = 1-a/(a+b) := by field_simp <;> ring
    linarith
  · have e : b/a = (a+b)/a-1 := by field_simp <;> ring
    linarith
lemma strict_gap (g j c d : ℝ) (hg : 0 < g) (hj : 1 ≤ j)
    (hc : 2 ≤ c) (hd : 0 < d) (hd' : d ≤ 1/5) :
    let t := (log (g+c)-log g)/(log (g+c+d)-log g)
    0 < (1-t)*log j + t*log (j+1+1) - log (j+1) := by
  dsimp only
  have hp : 0 < j := by linarith
  have hq : 0 < c := by linarith
  have hx := log_step hg hq
  have hy := log_step (add_pos hg hq) hd
  have hu := log_step hp zero_lt_one
  have hv := log_step (add_pos hp zero_lt_one) zero_lt_one
  have h1 : log (g+c+d)-log g > 0 := sub_pos.mpr (log_lt_log hg (by linarith))
  have h2 : log (g+c+d)-log (g+c) > 0 :=
    sub_pos.mpr (log_lt_log (by positivity) (by linarith))
  have h3 : 0 < log (j+1+1)-log (j+1) := lt_of_lt_of_le (by positivity) hv.1
  have ha := mul_le_mul hu.2 hy.2 h2.le (by positivity)
  have hb := mul_le_mul hx.1 hv.1 (by positivity) (sub_nonneg.mpr (log_le_log hg (by linarith)))
  have h : 1/j * (d/(g+c)) < c/(g+c) * (1/(j+1+1)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hd' hp.le, mul_le_mul_of_nonneg_right hc hp.le]
  have key := lt_of_le_of_lt ha (lt_of_lt_of_le h hb)
  field_simp
  linarith only [key]
end Tent
