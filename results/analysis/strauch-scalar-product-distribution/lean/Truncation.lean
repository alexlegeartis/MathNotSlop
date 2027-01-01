import Tail
open Finset
namespace Strauch
lemma telescoping_trunc (K:ℕ) :
    (∑ i ∈ range K, 1/((i:ℝ)+1)/((i:ℝ)+2)) = (K:ℝ)/(K+1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    field_simp
    <;> ring

lemma truncation_bound (K s:ℕ) :
    1-((K:ℝ)/(K+1))^s ≤ (s:ℝ)/(K+1) := by
  have hp : 0 ≤ (K:ℝ)/(K+1) := by positivity
  have h1 : (K:ℝ)/(K+1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  induction s with
  | zero => simp
  | succ s ih =>
    have hpow : ((K:ℝ)/(K+1))^s ≤ 1 :=
      pow_le_one₀ hp h1
    have hh : 1 - (K:ℝ)/(K+1) = 1/(K+1) := by field_simp; ring
    rw [pow_succ,Nat.cast_succ,add_div]
    calc
      _ = 1 - ((K:ℝ)/(K+1))^s +
        ((K:ℝ)/(K+1))^s*(1-(K:ℝ)/(K+1)) := by ring
      _ ≤ _ := add_le_add ih (by
        rw [hh]
        simpa using mul_le_mul_of_nonneg_right hpow (show 0≤1/((K:ℝ)+1) by positivity))
end Strauch
