import Weights
namespace PairSampling
lemma chooseBlockSize {S : ℝ} (hs : 0 < S) (hu : S ≤ 1) :
    ∃ m : ℕ, 1 ≤ (m : ℝ) ∧ 1/2 ≤ (m : ℝ)*Real.sqrt S ∧ (m : ℝ)*Real.sqrt S ≤ 1 := by
  let r := Real.sqrt S
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hr1 : r ≤ 1 := by simpa [r] using Real.sqrt_le_sqrt hu
  let m := ⌊1/r⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by simpa using (one_le_div hr).2 hr1)
  have hc : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hi : 1/r < (m:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨m,hc,?_,(le_div_iff₀ hr).mp (Nat.floor_le (by positivity))⟩
  change 1/2 ≤ (m:ℝ)*r
  have ht := (div_lt_iff₀ hr).mp hi
  nlinarith [mul_le_mul_of_nonneg_right hc hr.le]
end PairSampling
