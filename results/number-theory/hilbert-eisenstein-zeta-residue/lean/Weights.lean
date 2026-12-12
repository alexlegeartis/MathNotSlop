import Endpoint
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace EisensteinCongruence

theorem weights_are_multiples {D p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (cop : D.Coprime p) (e : ℤ) :
    (D ∣ k ∧ e ≤ (padicValNat p k : ℤ)) ↔ D*p^e.toNat ∣ k := by
  let : Fact p.Prime := ⟨hp⟩
  have E : e ≤ (padicValNat p k:ℤ) ↔ e.toNat ≤ padicValNat p k := by
    omega
  rw [E,← padicValNat_dvd_iff_le (ne_of_gt hk)]
  constructor
  · intro h
    exact (cop.pow_right _).mul_dvd_of_dvd_of_dvd h.1 h.2
  · intro h
    exact ⟨(dvd_mul_right D _).trans h,(dvd_mul_left (p^e.toNat) D).trans h⟩

theorem minimal_unrestricted_weight {D p : ℕ} (hD : 0 < D) (hp : p.Prime)
    (cop : D.Coprime p) (e : ℤ) :
    IsLeast {k : ℕ | 0 < k ∧ D ∣ k ∧ e ≤ (padicValNat p k:ℤ)} (D*p^e.toNat) := by
  have h0 : 0 < D*p^e.toNat := Nat.mul_pos hD (pow_pos hp.pos _)
  constructor
  · exact ⟨h0,(weights_are_multiples hp h0 cop e).mpr dvd_rfl⟩
  · intro k hk
    exact Nat.le_of_dvd hk.1 ((weights_are_multiples hp hk.1 cop e).mp hk.2)

theorem tame_coprime {D p : ℕ} (hp : p.Prime) (hD : D ∣ p-1) : D.Coprime p := by
  have h1 : 1 ≤ p := hp.pos
  have h : (p-1).Coprime p := ((Nat.coprime_self_sub_right h1).mpr (Nat.coprime_one_right p)).symm
  exact h.coprime_dvd_left hD

#print axioms weights_are_multiples
#print axioms minimal_unrestricted_weight
end EisensteinCongruence
