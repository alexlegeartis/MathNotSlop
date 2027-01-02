import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Real Filter
namespace AreaScale
lemma prefix_log {B : ℝ} (hb : 4 ≤ B) :
    ∀ᶠ N : ℝ in atTop, ∃ n : ℕ, B^(n+1)+1 ≤ N ∧ log N/(4*log B) ≤ n := by
  have hb1 : 1 < B := by linarith
  have h := Real.log_pos hb1
  filter_upwards [eventually_ge_atTop (B^4)] with N hn
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hl := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hl
  norm_num at hl
  have hp : 0 < log N := by linarith
  let n := ⌊log N/(2*log B)⌋₊
  have hu : (n:ℝ) ≤ log N/(2*log B) := Nat.floor_le (by positivity)
  have hd : log N/(2*log B) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at hu
  rw [div_lt_iff₀ (by positivity)] at hd
  refine ⟨n, ?_, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have ht : B^(n+2) ≤ N := by
    apply (Real.log_le_log_iff (by positivity) hN).mp
    rw [Real.log_pow]
    push_cast
    linarith
  apply le_trans _ ht
  rw [pow_succ B (n+1)]
  nlinarith [one_le_pow₀ hb1.le (n:=n+1)]
end AreaScale
