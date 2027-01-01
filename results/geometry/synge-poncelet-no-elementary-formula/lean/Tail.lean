import Base
namespace Synge
lemma four_inj : Function.Injective (fun n : ℕ => (4:ℂ)^n) := by
  intro i j h
  apply (pow_right_strictMono₀ (show (1:ℝ) < 4 by norm_num)).injective
  change (4:ℝ)^i = (4:ℝ)^j
  apply Complex.ofReal_injective
  push_cast; exact h
lemma tail_infinite (j : ℕ) : (Set.range (fun n : ℕ => x (n+j))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have hn : ((4*Real.pi/3:ℝ):ℂ) ≠ 0 := by simpa [x] using x_ne 0
  have h : a+j = b+j := four_inj (mul_left_cancel₀ hn hab)
  exact Nat.add_right_cancel h
end Synge
