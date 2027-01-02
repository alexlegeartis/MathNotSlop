import Base
open Finset
namespace Sofi
lemma factor {ι : Type*} [Fintype ι] (f : ι → ℝ) (b s M : ℝ)
    (hb : 0 < b) (hs : 0 < s) (he : b/s+b/2=1) (hm : 0 ≤ M)
    (hn : M^b=∑ j, |f j|^b) (hz : M=0 → f=0) :
    ∃ v u : ι → ℝ, (∀ j, 0 ≤ v j) ∧ (∑ j, v j ^ s) ≤ 1 ∧
      (∑ j, |u j|^2) ≤ M^2 ∧ ∀ j, v j * u j = f j := by
  rcases hm.eq_or_lt with h|h
  · subst M
    refine ⟨0,0,?_⟩
    simp [hz rfl,Real.zero_rpow hs.ne']
  let t := fun j => |f j| / M
  have ht (j) : 0 ≤ t j := div_nonneg (abs_nonneg _) h.le
  have ht1 : ∑ j, t j ^ b = 1 := by
    simp only [t,Real.div_rpow (abs_nonneg _) h.le,← Finset.sum_div,← hn]
    exact div_self (Real.rpow_pos_of_pos h b).ne'
  refine ⟨fun j => t j ^ (b/s),fun j =>
    if 0 ≤ f j then M * t j ^ (b/2) else -(M * t j ^ (b/2)),
    fun j => Real.rpow_nonneg (ht j) _, ?_, ?_, ?_⟩
  · simp only [← Real.rpow_mul (ht _),div_mul_cancel₀ b hs.ne',ht1,le_refl]
  · calc
      _ = ∑ j, M^2 * t j ^ b := by
        apply sum_congr rfl
        intro j _
        have p : (t j ^ (b/2))^2 = t j ^ b := by
          rw [← Real.rpow_mul_natCast (ht j)]
          norm_num <;> ring_nf
        dsimp only
        split <;> simp only [sq_abs,neg_sq,mul_pow,p]
      _ ≤ M^2 := by rw [← mul_sum,ht1,mul_one]
  · intro j
    have e : t j ^ (b/s) * (M * t j ^ (b/2)) = |f j| := by
      rw [mul_left_comm,← Real.rpow_add' (ht j) (show b/s+b/2 ≠ 0 by rw [he]; norm_num),he,
          Real.rpow_one,show t j = |f j|/M from rfl,mul_div_cancel₀ _ h.ne']
    dsimp only
    split
    · exact e.trans (abs_of_nonneg ‹_›)
    · rw [mul_neg,e,abs_of_neg (lt_of_not_ge ‹_›),neg_neg]
end Sofi
