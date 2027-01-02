import Overlap
namespace WaterSlope
open MeasureTheory Set
open scoped ENNReal
lemma small_shift (x : ℕ → ℝ) {r ε : ℝ} (hr : 0 < r) (he : r < ε/2)
    (M : ℕ) (U : Set ℝ) (hu : MeasurableSet U) (hf : volume U ≠ ∞)
    (hU : volume.real U ≤ ε/100) :
    ∃ k : ℕ, 0 < ((k:ℝ)+1)*r ∧ ((k:ℝ)+1)*r ≤ ε ∧
    (∑ i ∈ Finset.range M, volume.real (cell (x i) r k ∩ U)) ≤ (M:ℝ)*r/50 := by
  let N := ⌊ε/r⌋₊
  have he' : 0 < ε := by linarith
  have a : (N:ℝ)*r ≤ ε := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  have b : ε < ((N:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (ε/r))
  have c : ε/2 ≤ (N:ℝ)*r := by linarith
  have hn : 0 < N := Nat.pos_of_ne_zero (by intro h; rw [h] at c; norm_num at c; linarith)
  obtain ⟨k,hk,h⟩ := choose_shift x r hr M N hn U hu hf
  refine ⟨k,by positivity,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k+1 ≤ N from hk) :
      (k:ℝ)+1 ≤ N) hr.le).trans a
  · apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : 0 < (N:ℝ))
    apply h.trans
    have hl : volume.real U ≤ (N:ℝ)*r/50 := by linarith
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg M)).trans_eq (by ring)
end WaterSlope
