import BarrierCollisionBound
open scoped BigOperators
namespace OSP.Erdos413
open scoped Classical in
theorem injective_draw_mass_unnormalized {I P : Type*} [Fintype I] [Fintype P]
    (w : P → ℝ) (hw : 0 < ∑ p, w p) (hn : ∀ p, 0 ≤ w p) :
    let R := ∑ p, w p
    R ^ Fintype.card I * (1 - (Fintype.card I : ℝ)^2 * ((∑ p, w p ^ 2) / R^2)) ≤
      ∑ a : I → P, if Function.Injective a then ∏ k, w (a k) else 0 := by
  classical
  dsimp only
  let R := ∑ p, w p
  let v (p : P) := w p / R
  have hR : 0 < R := hw
  have hv : ∑ p, v p = 1 := by
    change (∑ p, w p / R) = 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hR.ne'
  have hv2 : ∑ p, v p ^ 2 = (∑ p, w p ^ 2) / R ^ 2 := by
    simp_rw [v, div_pow, div_eq_mul_inv]
    rw [Finset.sum_mul]
  have h := injective_draw_mass (I:=I) v hv (fun p => div_nonneg (hn p) hR.le)
  rw [hv2] at h
  have hs := mul_le_mul_of_nonneg_left h (pow_nonneg hR.le (Fintype.card I))
  refine hs.trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : Function.Injective a
  · rw [if_pos ha, if_pos ha]
    simp only [v, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
  · simp [ha]

#print axioms injective_draw_mass_unnormalized
end OSP.Erdos413
