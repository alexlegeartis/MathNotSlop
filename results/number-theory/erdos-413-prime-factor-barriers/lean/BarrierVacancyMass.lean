import BarrierPrimeDefect
open scoped BigOperators
namespace OSP.Erdos413

theorem scalar_log_vacancy (p m : ℝ) (hm : 0≤m) (hp : m<p) :
    0 ≤ -Real.log (1-m/p)-m/p ∧
    -Real.log (1-m/p)-m/p ≤ m^2/(p-m)^2 := by
  have P : 0<p := hm.trans_lt hp
  have T : 0<1-m/p := by rw [sub_pos,div_lt_iff₀ P,one_mul]; exact hp
  constructor
  · linarith only [Real.log_le_sub_one_of_pos T]
  · have H := Real.log_le_sub_one_of_pos (inv_pos.mpr T)
    rw [Real.log_inv] at H
    have H' : (1-m/p)⁻¹ - 1 - m/p = m^2/(p*(p-m)) := by
      field_simp [P.ne',sub_ne_zero.mpr hp.ne']
      <;> ring
    calc
      _ ≤ (1-m/p)⁻¹-1-m/p := sub_le_sub_right H _
      _ = _ := H'
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hp.le)

theorem vacancy_log_defect (P : Finset ℕ) {A m : ℕ} (hA : 0<A) (hm : 2*m≤A)
    (hP : ∀ p ∈ P, A < p) :
    (∑ p ∈ P, (-Real.log (1-(m:ℝ)/(p:ℝ))-(m:ℝ)/(p:ℝ))) ≤ 4*(m:ℝ)^2/A := by
  calc
    _ ≤ ∑ p ∈ P, (m:ℝ)^2/((p:ℝ)-m)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact (scalar_log_vacancy p m (Nat.cast_nonneg _) (by exact_mod_cast (show m<p by have h:=hP p hp;omega))).2
    _ = (m:ℝ)^2 * ∑ p ∈ P, (1:ℝ)/((p:ℝ)-m)^2 := by
      rw [Finset.mul_sum]
      simp only [mul_one_div]
    _ ≤ (m:ℝ)^2 * (4/(A:ℝ)) :=
      mul_le_mul_of_nonneg_left (shifted_prime_defect P hA hm hP) (sq_nonneg _)
    _ = _ := by ring

theorem prime_mass_defect (P : Finset ℕ) {A m : ℕ} (hA : 0<A) (hm : 2*m≤A)
    (hP : ∀ p ∈ P, A < p) :
    (∑ p ∈ P, ((1:ℝ)/((p:ℝ)-m)-(1:ℝ)/p)) ≤ 4*(m:ℝ)/A := by
  calc
    _ ≤ ∑ p ∈ P, (m:ℝ)/((p:ℝ)-m)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      have h := hP p hp
      have H : (m:ℝ)<(p:ℝ) := by exact_mod_cast (show m<p by omega)
      have V : (0:ℝ)<(p:ℝ) := (Nat.cast_nonneg _).trans_lt H
      have Psub : (0:ℝ)<(p:ℝ)-m := sub_pos.mpr H
      calc
        _ = (m:ℝ)/((p:ℝ)*((p:ℝ)-m)) := by field_simp [V.ne',Psub.ne'] <;> ring
        _ ≤ _ := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) m]) Psub.le
    _ = (m:ℝ) * ∑ p ∈ P, (1:ℝ)/((p:ℝ)-m)^2 := by
      rw [Finset.mul_sum]
      simp only [mul_one_div]
    _ ≤ (m:ℝ) * (4/(A:ℝ)) :=
      mul_le_mul_of_nonneg_left (shifted_prime_defect P hA hm hP) (Nat.cast_nonneg _)
    _ = _ := by ring

#print axioms vacancy_log_defect
#print axioms prime_mass_defect
end OSP.Erdos413
