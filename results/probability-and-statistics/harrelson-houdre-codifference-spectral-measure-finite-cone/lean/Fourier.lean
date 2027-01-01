import Core
open scoped ComplexConjugate
open Finset
namespace Codiff
theorem expand_sqpoly {m : ℕ} (u : Vec m) (z : ℂ) (hz : Complex.normSq z = 1) :
    (sqpoly u z : ℂ) = ∑ i : Fin (m+1), ∑ j : Fin (m+1),
      (u i * conj (u j)) * z ^ ((i.val : ℤ) - j.val) := by
  have he : z * conj z = 1 := by rw [Complex.mul_conj, hz]; simp
  have nz : z ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hc : conj z = z⁻¹ := (inv_eq_of_mul_eq_one_right he).symm
  unfold sqpoly
  rw [← Complex.mul_conj]
  unfold poly
  rw [map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul, map_pow, hc, zpow_sub₀ nz, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  ring

theorem extract_lag {m : ℕ} (u : Vec m) (h : ℕ) :
    (∑ i : Fin (m+1), ∑ j : Fin (m+1),
      if i.val+h=j.val then u i * conj (u j) else 0) = lag u h := by
  unfold lag
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val+h < m+1
  · rw [dif_pos hi]
    rw [sum_eq_single (⟨i.val+h,hi⟩ : Fin (m+1))]
    · simp
    · intro j _ hj
      exact if_neg (fun e => hj (Fin.ext e.symm))
    · simp
  · rw [dif_neg hi]
    apply sum_eq_zero
    intro j _
    exact if_neg (by omega)
end Codiff
