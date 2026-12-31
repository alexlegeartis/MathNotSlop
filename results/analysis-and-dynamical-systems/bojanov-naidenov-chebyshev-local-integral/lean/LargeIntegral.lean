import LargeSlope
import IntegralGap
namespace BN
open Polynomial Set MeasureTheory
open scoped Interval

theorem etaN2 (n : Nat) (hn : 100000≤n) : eta n 2=leftN n := by
  unfold eta leftN tN c
  rw [←Real.cos_pi_sub]
  congr 1
  rw [Nat.cast_sub (by omega : 2≤n)]
  have hn' : (n:ℝ)≠0 := by positivity
  push_cast
  field_simp

theorem etaN3 (n : Nat) (hn : 100000≤n) : eta n 3=rightN n := by
  unfold eta rightN
  rw [←Real.cos_pi_sub]
  congr 1
  rw [Nat.cast_sub (by omega : 3≤n)]
  have hn' : (n:ℝ)≠0 := by positivity
  push_cast
  field_simp

theorem large_admissible (n : Nat) (hn : 100000≤n) : Admissible n (P n (aN n)) := by
  have ha := aN_bounds n hn
  have hP := large_P_lower n hn
  have hT := large_T_upper n hn (leftN n) ⟨le_rfl,(leftN_lt_rightN n hn).le⟩
  have hnp : (0:ℝ)<n := by positivity
  refine ⟨P_natDegree_le _ _,fun x hx=>P_norm_le _ _ _ ha.1 ha.2 (abs_le.mpr hx),?_,?_⟩
  · intro h
    rw [h] at hP
    nlinarith [sq_pos_of_pos hnp]
  · intro h
    rw [h,derivative_neg,eval_neg,abs_neg] at hP
    nlinarith [sq_pos_of_pos hnp]

theorem large_original_reversal (n : Nat) (hn : 100000≤n) :
    ∃ p : Nat, 0<p ∧ Admissible n (P n (aN n)) ∧ Phi (fun t : ℝ => t^p) ∧
      (∫ x in eta n 2..eta n 3, |(T n).derivative.eval x|^p) <
      ∫ x in eta n 2..eta n 3, |(P n (aN n)).derivative.eval x|^p := by
  have hn' : (0:ℝ)<n := by positivity
  have hU : 0<(132/1000:ℝ)*(n:ℝ)^2 := by positivity
  have hUL : (132/1000:ℝ)*(n:ℝ)^2<(1325/10000:ℝ)*(n:ℝ)^2 :=
    mul_lt_mul_of_pos_right (by norm_num) (pow_pos hn' _)
  obtain ⟨p,hp,hφ,hrev⟩ := integral_from_endpoint_gap (P n (aN n)) (T n) (leftN n) (rightN n)
      ((132/1000:ℝ)*(n:ℝ)^2) ((1325/10000:ℝ)*(n:ℝ)^2) (leftN_lt_rightN n hn)
      hU hUL (large_P_lower n hn) (large_T_upper n hn)
  refine ⟨p,hp,large_admissible n hn,hφ,?_⟩
  rw [etaN2 n hn,etaN3 n hn]
  exact hrev

theorem all_large_degrees_counterexample :
    ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ (P : Polynomial ℝ) (p : Nat), 0<p ∧ Admissible n P ∧ Phi (fun t : ℝ => t^p) ∧
        (∫ x in eta n 2..eta n 3,|(T n).derivative.eval x|^p) <
          ∫ x in eta n 2..eta n 3,|P.derivative.eval x|^p := by
  refine ⟨100000,?_⟩
  intro n hn
  obtain ⟨p,hp,ha,hφ,hrev⟩ := large_original_reversal n hn
  exact ⟨P n (aN n),p,hp,ha,hφ,hrev⟩

#print axioms large_original_reversal
#print axioms all_large_degrees_counterexample
end BN
