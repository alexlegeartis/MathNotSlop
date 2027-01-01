import ContactRec
namespace DK
lemma gap_second (p : Params) (F : ℕ → ℕ → ℝ)
    (init : ∀ j, F 0 j = (j:ℝ)^2)
    (zero : ∀ t, F (t+1) 0 = (1-p.d)*F t 0+p.d*F t 1)
    (step : ∀ t j, 0 < j → F (t+1) j = u p*F t (j+1)+v p*F t (j-1)+w p*F t j)
    (t j : ℕ) : F t j ≤ ((j:ℝ)+p.d*t)^2 + t := by
  obtain ⟨hu,hv,hw⟩ := prob_nonneg p
  induction t generalizing j with
  | zero => simp [init]
  | succ t ih =>
    rw [Nat.cast_succ]
    by_cases hj : j=0
    · subst j
      rw [zero,Nat.cast_zero]
      have a0 := mul_le_mul_of_nonneg_left (ih 0) (sub_nonneg.mpr (show p.d ≤ 1 by linarith [p.hd1]))
      have a1 := mul_le_mul_of_nonneg_left (ih 1) p.hd.le
      simp only [Nat.cast_zero,Nat.cast_one] at a0 a1
      nlinarith only [a0,a1,p.hd1,sq_nonneg p.d]
    rw [step t j (by omega)]
    have l := mul_le_mul_of_nonneg_left (ih (j+1)) hu
    have r := mul_le_mul_of_nonneg_left (ih (j-1)) hv
    have c := mul_le_mul_of_nonneg_left (ih j) hw
    rw [Nat.cast_add,Nat.cast_one] at l
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at r
    have h : u p*(((j:ℝ)+1+p.d*t)^2+t)+v p*(((j:ℝ)-1+p.d*t)^2+t)+w p*((j+p.d*t)^2+t)
        = ((j:ℝ)+p.d*(t+1))^2+t+(u p+v p)-p.d^2 := by
      unfold u v w a
      ring
    linarith only [l,r,c,h,prob_sum p,hw,sq_nonneg p.d]
end DK
