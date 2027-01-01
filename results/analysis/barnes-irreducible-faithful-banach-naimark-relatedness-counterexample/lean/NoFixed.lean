import Bern
open Filter
namespace Barnes
theorem no_fixed_right {R : Type*} [NormedRing R] [NormOneClass R]
    {T U A : R} (ht : PowerDecay T) (hu : Commute T U)
    (ha : A = A * (T * U)) : A = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let r := 1 / (‖U‖ + 1)
  have hr : 0 < r := by unfold r; positivity
  have hlt : r * ‖U‖ < 1 := by
    rw [show r * ‖U‖ = ‖U‖ / (‖U‖ + 1) by unfold r; ring]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨n,h1,h2⟩ := ((ht r hr).and (eventually_gt_atTop 0)).exists
  have hh : ∀ k : ℕ, A * (T * U)^k = A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,← mul_assoc,ih,← ha]
  have hsmall : ‖(T * U)^n‖ < 1 := by
    rw [hu.mul_pow]
    refine (norm_mul_le _ _).trans_lt ?_
    have hb := mul_le_mul h1 (norm_pow_le U n) (norm_nonneg _) (pow_nonneg hr.le n)
    rw [← mul_pow] at hb
    exact hb.trans_lt (pow_lt_one₀ (by positivity) hlt h2.ne')
  have hf := (norm_mul_le A ((T * U)^n)).trans_lt (mul_lt_of_lt_one_right hp hsmall)
  rw [hh] at hf
  exact lt_irrefl _ hf
end Barnes
