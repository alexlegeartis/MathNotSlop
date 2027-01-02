import LogWeights
namespace Water
open Real
lemma modulus_major {α : ℝ} (ha : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ℕ) (d : ℝ), 0 < d → d ≤ 1 →
      wlog α i * (d*(log (exp 1/d))^α) ≤ K*(d+1/((i:ℝ)+2)^2) := by
  let r := 1/(2*α)
  let L := log 2
  have hL : 0 < L := log_pos (by norm_num)
  have hr : 0 < r := by unfold r; positivity
  let A := (1/L+4)^α
  let B := L^(-α) * (Real.sqrt (exp 1) / r^α)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro i d hd hd'
  let x := (i:ℝ)+2
  have xp : 0 < x := by unfold x; positivity
  have yl : L ≤ log x := log_le_log (by norm_num) (by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) i])
  have yp := hL.trans_le yl
  have ep : 0 < exp 1/d := by positivity
  have et : 0 ≤ log (exp 1/d) := log_nonneg ((one_le_div hd).mpr
    (hd'.trans (Real.one_le_exp_iff.mpr (by norm_num))))
  change (log x)^(-α) * (d*(log (exp 1/d))^α) ≤ max A B*(d+1/x^2)
  by_cases big : 1 ≤ d*x^4
  · have b : exp 1/d ≤ exp 1*x^4 := by
      rw [div_le_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left big (exp_pos 1).le]
    have l := log_le_log ep b
    rw [log_mul (exp_pos 1).ne' (by positivity), log_exp, log_pow] at l
    have t : log (exp 1/d) ≤ (1/L+4)*log x := by
      have z := (one_le_div hL).mpr yl
      rw [div_eq_mul_inv] at z
      norm_num at l
      rw [one_div]
      nlinarith
    have v := rpow_le_rpow et t ha.le
    rw [Real.mul_rpow (by positivity) yp.le] at v
    apply le_trans _ (mul_le_mul (le_max_left A B) (le_add_of_nonneg_right
      (by positivity : 0 ≤ 1/x^2)) hd.le (hA.le.trans (le_max_left _ _)))
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v hd.le)
      (by positivity : 0 ≤ (log x)^(-α))).trans
    rw [Real.rpow_neg yp.le]
    unfold A
    exact le_of_eq (by field_simp)
  · have v := rpow_le_rpow et (Real.log_le_rpow_div ep.le hr) ha.le
    rw [Real.div_rpow (by positivity) hr.le, ← Real.rpow_mul ep.le,
      show r*α = 1/2 by unfold r; field_simp, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (exp_pos 1).le] at v
    have sq : Real.sqrt d ≤ 1/x^2 := by
      have hx : 0 < x^2 := by positivity
      rw [le_div_iff₀ hx]
      nlinarith [show (Real.sqrt d * x^2)^2 ≤ 1 by
        rw [mul_pow, Real.sq_sqrt hd.le, ← pow_mul]; exact (lt_of_not_ge big).le]
    have w : (log x)^(-α) ≤ L^(-α) := by
      rw [Real.rpow_neg yp.le,Real.rpow_neg hL.le,← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (rpow_le_rpow hL.le yl ha.le)
    calc
      _ ≤ L^(-α) * (d*(Real.sqrt (exp 1)/Real.sqrt d/r^α)) :=
        mul_le_mul w (mul_le_mul_of_nonneg_left v hd.le) (by positivity) (by positivity)
      _ = B * Real.sqrt d := by
        unfold B
        have hsd : 0 < Real.sqrt d := by positivity
        field_simp
        <;> nlinarith [Real.sq_sqrt hd.le]
      _ ≤ _ := mul_le_mul (le_max_right _ _) (sq.trans (le_add_of_nonneg_left hd.le))
        (Real.sqrt_nonneg d) (hB.le.trans (le_max_right _ _))
end Water
