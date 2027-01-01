module
public import Symbols
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.Linarith

@[expose] public section
open scoped ComplexConjugate BigOperators
open Polynomial
namespace TDBF

noncomputable def p2C : ℂ[X] := (X-C w)*(X-C wbar)
theorem p2C_eq : p2C=X^2-C (6/5)*X+1 := by
  unfold p2C
  calc
    _ = X^2-C (w+wbar)*X+C (w*wbar) := by rw [C.map_add,C.map_mul]; ring
    _ = _ := by rw [w_sum,w_prod,C.map_one]

theorem p_eq (k : ℕ) : p k=if k=0 then p2C else p2C*(X^k-1) := by
  have hp : (p2.map (algebraMap ℝ ℂ))=p2C := by
    rw [p2C_eq,p2]
    simp
  by_cases hk : k=0
  · simp [p,pR,hk,hp]
  · simp [p,pR,hk,hp]

theorem p2C_monic : p2C.Monic := (monic_X_sub_C w).mul (monic_X_sub_C wbar)
theorem p2C_deg : p2C.natDegree=2 := by
  unfold p2C
  rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
    natDegree_X_sub_C,natDegree_X_sub_C]
theorem p_monic (k : ℕ) : (p k).Monic := by
  rw [p_eq]
  split_ifs with hk
  · exact p2C_monic
  · exact p2C_monic.mul (by simpa using monic_X_pow_sub_C (1:ℂ) hk)
theorem p_deg (k : ℕ) : (p k).natDegree=2+k := by
  rw [p_eq]
  split_ifs with hk
  · simp [p2C_deg,hk]
  · have hm : (X^k-1:ℂ[X]).Monic := by simpa using monic_X_pow_sub_C (1:ℂ) hk
    have hd : (X^k-1:ℂ[X]).natDegree=k := by simpa using (natDegree_X_pow_sub_C (n:=k) (r:= (1:ℂ)))
    rw [natDegree_mul p2C_monic.ne_zero hm.ne_zero,p2C_deg,hd]
theorem p_lc (k : ℕ) : (p k).coeff (2+k)=1 := by
  rw [←p_deg k]
  exact (p_monic k).coeff_natDegree

theorem p_constant (k : ℕ) : (p k).coeff 0=if k=0 then 1 else -1 := by
  rw [p_eq,coeff_zero_eq_eval_zero]
  split_ifs with hk <;> simp [p2C,w_prod,zero_pow,hk]
theorem p_real_coeff (k j : ℕ) : conj ((p k).coeff j)=(p k).coeff j := by
  unfold p
  rw [coeff_map]
  exact Complex.conj_ofReal _
theorem p_root (k : ℕ) (i : RootIdx k) : (p k).eval (roots k i)=0 := by
  rw [p_eq]
  cases i with
  | inl a =>
    have hh : p2C.eval (roots k (.inl a))=0 := by
      fin_cases a <;> simp [roots,p2C]
    split_ifs <;> simp [hh]
  | inr j =>
    have hk : k≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
    rw [if_neg hk]
    simp [roots,ζ_pow_root hk]

theorem p_eval_conj (k : ℕ) (z : ℂ) : (p k).eval (conj z)=conj ((p k).eval z) := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  simp [map_sum,map_mul,map_pow,p_real_coeff]

theorem wbar_norm : ‖wbar‖=1 := by simp [wbar_conj,w_norm]
theorem p2_norm_bound {z : ℂ} (hz : ‖z‖=1) : ‖p2C.eval z‖≤4 := by
  simp only [p2C,eval_mul,eval_sub,eval_X,eval_C,norm_mul]
  have h1 := norm_sub_le z w
  have h2 := norm_sub_le z wbar
  rw [hz,w_norm] at h1
  rw [hz,wbar_norm] at h2
  nlinarith [norm_nonneg (z-w),norm_nonneg (z-wbar)]
theorem p_norm_bound (k : ℕ) {z : ℂ} (hz : ‖z‖=1) : ‖(p k).eval z‖≤2^(2+k) := by
  rw [p_eq]
  split_ifs with hk
  · norm_num [hk]; exact p2_norm_bound hz
  · have h1 := p2_norm_bound hz
    have h2 : ‖z^k-1‖≤2 := by
      calc
        _ ≤ ‖z^k‖+‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by simp [norm_pow,hz]; norm_num
    have hpow : (2:ℝ)≤2^k := by
      calc
        (2:ℝ) = 2^1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.mpr hk)
    simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,norm_mul,pow_add]
    norm_num
    exact (mul_le_mul h1 (h2.trans hpow) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
noncomputable def symbol (k : ℕ) (z : ℂ) : ℝ := ((4:ℝ)^(2+k))⁻¹ * ‖(p k).eval z‖^2

theorem symbol_nonneg (k : ℕ) (z : ℂ) : 0≤symbol k z := by unfold symbol; positivity
theorem symbol_even (k : ℕ) (z : ℂ) : symbol k (conj z)=symbol k z := by
  simp [symbol,p_eval_conj]
theorem symbol_le_one (k : ℕ) {z : ℂ} (hz : ‖z‖=1) : symbol k z≤1 := by
  have h := p_norm_bound k hz
  have hh : ‖(p k).eval z‖^2≤(4:ℝ)^(2+k) := by
    calc
      _ ≤ ((2:ℝ)^(2+k))^2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  unfold symbol
  rw [inv_mul_eq_div,div_le_one (by positivity)]
  exact hh
end TDBF
