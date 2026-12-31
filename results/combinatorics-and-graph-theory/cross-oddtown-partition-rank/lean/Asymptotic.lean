import Complete
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

theorem valid_shape_odd_iff (k t b ell : ℕ) :
    ValidShape k t b ell ↔
      1≤b ∧ b≤ell ∧ ell+b≤k ∧ ell<t ∧ Odd ((b-1).choose (t-1-ell)) := by
  simp only [ValidShape, ne_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]

-- The counterexample works for arbitrarily large ground size, not only
-- a finite exceptional range. This is the ordinary asymptotic convention.
theorem no_eventual_bound_of_degree_lt {k t : ℕ} (hk : 2≤k)
    (hdpos : 0<degree (thresholdProfile k t))
    (hdlt : degree (thresholdProfile k t)<k/2) :
    ¬ ∃ C N : ℕ, ∀ m n : ℕ, N≤n → ∀ A : Fin k → Fin m → Finset (Fin n),
      (∀ a, Function.Injective (A a)) →
      (∀ i, 2 ∣ intersectionSize A i ↔ t≤(Finset.univ.image i).card) → m^(k/2)≤C*n := by
  classical
  rintro ⟨C,N,H⟩
  let D := Fintype.card (Part k)*2+k
  have hNpow : 0 < (2:ℕ)^N := pow_pos (by decide) _
  let m := C*D+2*k+2^N+1
  let f := thresholdProfile k t
  let d := degree f
  let n := minGround f hk m
  have hh := (nonconstant_profile_exact_bounds f hk hdpos m (by dsimp only [m]; omega)).2
  have hn : n ≤ D*m^d := hh
  have hN : N≤n := by
    have hm : 2^N<m := by dsimp only [m]; omega
    exact (Nat.le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr hm)).trans
      (binaryLabel_lower f hk (minGround_realizes f hk m))
  obtain ⟨A,hA,hP⟩ := minGround_realizes f hk m
  have hC := H m n hN A hA ((threshold_original_condition A).mp hP)
  have hpow : m^(d+1)≤m^(k/2) := Nat.pow_le_pow_right (by dsimp only [m]; omega) (by exact hdlt)
  have hh' : m^(d+1)≤C*D*m^d := hpow.trans (hC.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hn))
  have hpos : 0<m^d := pow_pos (by dsimp only [m]; omega) _
  have hmul : m*m^d≤(C*D)*m^d := by rw [Nat.mul_comm m, ← pow_succ]; exact hh'
  have hc := Nat.le_of_mul_le_mul_right hmul hpos
  dsimp only [m] at hc
  omega

theorem conjecture1_false_eventual :
    ¬ ∃ C N : ℕ, ∀ m n : ℕ, N≤n → ∀ A : Fin 6 → Fin m → Finset (Fin n),
      (∀ a, Function.Injective (A a)) →
      (∀ i, 2 ∣ intersectionSize A i ↔ 5≤(Finset.univ.image i).card) → m^3≤C*n :=
  no_eventual_bound_of_degree_lt (k:=6) (t:=5) (by decide)
    (by rw [degree_6_5]; decide) (by rw [degree_6_5]; decide)

end CrossOddtown

