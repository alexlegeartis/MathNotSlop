import LargeIntegral
namespace BN
open Polynomial Set MeasureTheory
open scoped Interval

theorem T_coeff_top_pos (n : Nat) : 0<(T n).coeff n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n h₀ h₁ =>
    rw [T,coeff_sub,mul_assoc,coeff_C_mul,coeff_X_mul]
    rw [coeff_eq_zero_of_natDegree_lt (show (T n).natDegree<n+2 by have H := T_natDegree_le n; omega),sub_zero]
    positivity

theorem T_exact_degree (n : Nat) : (T n).natDegree=n :=
  le_antisymm (T_natDegree_le n) (le_natDegree_of_ne_zero (ne_of_gt (T_coeff_top_pos n)))

theorem K_lt_a_sq (n : Nat) (hn : 1≤n) (a : ℝ) (ha : 0<a) (ha1 : a<1) : K n a<a^2 := by
  have ha2 : 0<a^2 := pow_pos ha 2
  have hpow : a^(2*n)≤a^2 := pow_le_pow_of_le_one ha.le ha1.le (by omega)
  have hc : 0≤1-a^2 := by nlinarith
  unfold K
  calc
    _ ≤ (1-a^2)*a^2 := mul_le_mul_of_nonneg_left hpow hc
    _ < _ := by nlinarith [sq_pos_of_pos ha2]

theorem P_exact_degree (n : Nat) (hn : 1≤n) (a : ℝ) (ha : 0<a) (ha1 : a<1) :
    (P n a).natDegree=n := by
  have hN : 0<(N n a).coeff (n+1) := by
    have H₀ : (T n).coeff (n+1)=0 := coeff_eq_zero_of_natDegree_lt ((T_natDegree_le n).trans_lt (by omega))
    have H₁ : (T (n-1)).coeff (n+1)=0 := coeff_eq_zero_of_natDegree_lt ((T_natDegree_le (n-1)).trans_lt (by omega))
    simp only [N,coeff_add,coeff_C_mul,H₀,H₁,mul_zero,zero_add]
    exact mul_pos (sub_pos.mpr (K_lt_a_sq n hn a ha ha1)) (T_coeff_top_pos _)
  have hNl : n+1≤(N n a).natDegree := le_natDegree_of_ne_zero (ne_of_gt hN)
  have hD : (D a).natDegree≤1 := by
    unfold D
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [natDegree_C]; norm_num
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hDC : (D a*C (1+err n a)).natDegree≤1 := by
    calc
      _ ≤ (D a).natDegree + (C (1+err n a)).natDegree := natDegree_mul_le
      _ ≤ 1 := by simpa using hD
  have H := rational_polynomial n hn a ha.le
  have H' := natDegree_mul_le (p:=D a*C (1+err n a)) (q:=P n a)
  rw [H] at H'
  exact le_antisymm (P_natDegree_le n a) (by omega)

theorem P11_exact_degree : P11.natDegree=11 := P_exact_degree 11 (by decide) (6/11) (by norm_num) (by norm_num)

theorem large_exact_degree (n : Nat) (hn : 100000≤n) : (P n (aN n)).natDegree=n := by
  apply P_exact_degree n (by omega) (aN n)
  · unfold aN
    linarith [(tN_bounds n hn).2]
  · exact (aN_bounds n hn).2

theorem all_large_degrees_counterexample_exact :
    ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ (P : Polynomial ℝ) (p : Nat), P.natDegree=n ∧ 0<p ∧ Admissible n P ∧ Phi (fun t : ℝ => t^p) ∧
        (∫ x in eta n 2..eta n 3,|(T n).derivative.eval x|^p) <
          ∫ x in eta n 2..eta n 3,|P.derivative.eval x|^p := by
  refine ⟨100000,?_⟩
  intro n hn
  obtain ⟨p,hp,ha,hφ,hrev⟩ := large_original_reversal n hn
  exact ⟨P n (aN n),p,large_exact_degree n hn,hp,ha,hφ,hrev⟩

#print axioms P_exact_degree
#print axioms P11_exact_degree
#print axioms all_large_degrees_counterexample_exact
end BN
