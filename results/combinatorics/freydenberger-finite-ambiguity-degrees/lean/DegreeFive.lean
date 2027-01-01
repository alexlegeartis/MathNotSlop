import Mathlib.Tactic.NormNum
namespace AmbiguityBridge
theorem five_not_product (m n : ℕ) : 5 ≠ 2^m * 3^n := by
  intro h
  cases m with
  | succ k =>
    rw [pow_succ, mul_comm (2^k), mul_assoc] at h
    omega
  | zero =>
    simp only [pow_zero, one_mul] at h
    cases n with
    | zero => norm_num at h
    | succ k =>
      rw [pow_succ] at h
      omega

theorem extract_five {α : Type*} (degree : α → ℕ → Prop)
    (family : ∀ r : ℕ, 1 ≤ r → ∃ p, degree p (2^r+1)) :
    ∃ p d, degree p d ∧ d = 5 ∧ ∀ m n : ℕ, d ≠ 2^m * 3^n := by
  obtain ⟨p,hp⟩ := family 2 (by decide)
  exact ⟨p,5,hp,rfl,five_not_product⟩
end AmbiguityBridge
