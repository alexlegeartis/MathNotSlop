import Moments
open Finset
namespace EffectiveBlock
theorem lower (h m n : ℕ) (hh : h ≤ m / 2) (hm : m ≤ n)
    (q a : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hb : ∀ j : ℕ, j ≤ m → a ≤ q^j) :
    a * (m:ℝ)^3 / 8 ≤
      ∑ i ∈ Ico h n, ((i+1:ℕ):ℝ)^2 * q^(i+1) := by
  let s := Ico (m/2) m
  have sub : s ⊆ Ico h n := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨hh.trans hl, hr.trans_le hm⟩
  have hc : (m:ℝ) ≤ 2 * (s.card:ℝ) := by
    exact_mod_cast (show m ≤ 2 * s.card by unfold s; rw [Nat.card_Ico]; omega)
  calc
    _ ≤ (s.card:ℝ) * (((m:ℝ)/2)^2*a) := by
      nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (m:ℝ)^2*a by positivity)]
    _ = ∑ _i ∈ s, ((m:ℝ)/2)^2*a := by simp
    _ ≤ ∑ i ∈ s, ((i+1:ℕ):ℝ)^2 * q^(i+1) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl,hr⟩ := mem_Ico.mp hi
      have hi' : (m:ℝ) ≤ 2 * ((i+1:ℕ):ℝ) := by
        exact_mod_cast (show m ≤ 2*(i+1) by omega)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (hb _ hr) ha (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
end EffectiveBlock
