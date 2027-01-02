import Mathlib.Tactic
namespace FGP
lemma residue_select {M m : ℕ} (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M) (b : ℤ) :
    ∃ a : ℕ, a < M ∧ ∀ p : ℕ, p % M = a → ∃ k : ℤ, b + (p : ℤ) = (m : ℤ) * k := by
  have pos : (0 : ℤ) < M := by omega
  have hi := Int.emod_lt_of_pos (-b) pos
  have lo := Int.emod_nonneg (-b) pos.ne'
  refine ⟨((-b) % (M : ℤ)).toNat, by omega, ?_⟩
  intro p hp
  have e : ((p % M : ℕ) : ℤ) + (M : ℤ) * ((p / M : ℕ) : ℤ) = (p : ℤ) := by
    exact_mod_cast Nat.mod_add_div p M
  rw [hp, Int.toNat_of_nonneg lo] at e
  have hd' : (m : ℤ) ∣ (M : ℤ) := by exact_mod_cast hd
  change (m : ℤ) ∣ b + (p : ℤ)
  apply dvd_trans hd'
  refine ⟨((p / M : ℕ) : ℤ) - (-b) / M, ?_⟩
  rw [mul_sub]
  have g := Int.emod_add_mul_ediv (-b) (M : ℤ)
  omega

lemma multiple_in_interval {h : ℤ} (hne : h ≠ 0) (s : ℤ) :
    ∃ k : ℤ, s ≤ h*k ∧ h*k < s + (h.natAbs : ℤ) := by
  refine ⟨-((-s) / h), ?_⟩
  rw [mul_neg]
  have lo := Int.emod_nonneg (-s) hne
  have hi := Int.emod_lt (-s) hne
  have e := Int.emod_add_mul_ediv (-s) h
  omega
end FGP
