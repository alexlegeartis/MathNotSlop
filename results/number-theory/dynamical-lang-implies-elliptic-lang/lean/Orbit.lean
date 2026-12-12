import Moduli

namespace DynamicalLang

theorem doubling_orbit_injective {G S : Type*} [AddCommGroup G]
    (P : G) (x : G → S)
    (ht : ∀ n : ℕ, n ≠ 0 → n • P ≠ 0)
    (fiber : ∀ A B, x A = x B → A = B ∨ A = -B) :
    Function.Injective (fun n : ℕ => x ((2^n : ℕ) • P)) := by
  intro n m h
  wlog nm : n ≤ m generalizing n m
  · exact (this h.symm (le_of_not_ge nm)).symm
  by_contra hn
  have lt : n < m := lt_of_le_of_ne nm hn
  have hp : (2:ℕ)^n < 2^m := Nat.pow_lt_pow_right (by decide) lt
  rcases fiber _ _ h with hs | hs
  · apply ht (2^m-2^n) (by omega)
    rw [← Nat.sub_add_cancel hp.le, add_nsmul] at hs
    exact add_left_cancel (a := (2^n : ℕ) • P) (by simpa [add_comm] using hs.symm)
  · apply ht (2^n+2^m) (by have := Nat.two_pow_pos n; omega)
    rw [add_nsmul, hs, neg_add_cancel]

#print axioms doubling_orbit_injective

end DynamicalLang
