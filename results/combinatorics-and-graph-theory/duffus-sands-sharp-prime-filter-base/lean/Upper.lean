import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
open Real Set
namespace DS
lemma upper_scalar {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (htn : t ≤ n)
    {q : ℝ} (hq : (n:ℝ)^(1/((n:ℝ)-1)) ≤ q) : (n:ℝ) ≤ t*q^(n-t) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have htn' : (t:ℝ) ≤ n := by exact_mod_cast htn
  have np := zero_lt_one.trans hn'
  have tp := zero_lt_one.trans_le ht'
  have qp := (Real.rpow_pos_of_pos np (1/((n:ℝ)-1))).trans_le hq
  have dn := sub_pos.mpr hn'
  let a := ((n:ℝ)-t)/((n:ℝ)-1)
  let b := ((t:ℝ)-1)/((n:ℝ)-1)
  have h1 : 0 ≤ a := div_nonneg (sub_nonneg.mpr htn') dn.le
  have h2 : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht') dn.le
  have e : a+b=1 := by unfold a b; field_simp; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Ioi 0 from Set.mem_Ioi.mpr (by norm_num))
    (show (n:ℝ) ∈ Ioi 0 from np) h1 h2 e
  simp only [smul_eq_mul,log_one,mul_zero,zero_add,mul_one] at h
  rw [show a+b*(n:ℝ)=t by unfold a b; field_simp; ring] at h
  have hl := Real.log_le_log (Real.rpow_pos_of_pos np _) hq
  rw [Real.log_rpow np] at hl
  apply (Real.log_le_log_iff np (mul_pos tp (pow_pos qp (n-t)))).mp
  rw [Real.log_mul tp.ne' (pow_pos qp _).ne',Real.log_pow,Nat.cast_sub htn]
  refine le_trans ?_ (add_le_add h (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr htn')))
  apply le_of_eq
  unfold b
  field_simp
  ring
end DS
