import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem integer_step_gap {n k : ℕ} (hn : 0<n) (hnd : ¬4∣n) :
    1/(n:ℝ) ≤ |1-4*(k:ℝ)/n| := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have H : (n:ℤ)-4*(k:ℤ)≠0 := by
    intro e
    have E : n=4*k := by omega
    exact hnd ⟨k,E⟩
  have Habs : (1:ℤ)≤|(n:ℤ)-4*(k:ℤ)| := by
    have hp : (0:ℤ) < |(n:ℤ)-4*(k:ℤ)| := abs_pos.mpr H
    omega
  have Hreal : (1:ℝ)≤|(n:ℝ)-4*(k:ℝ)| := by exact_mod_cast Habs
  have E : 1-4*(k:ℝ)/n=((n:ℝ)-4*k)/n := by field_simp
  rw [E,abs_div,abs_of_pos hN]
  exact div_le_div_of_nonneg_right Hreal hN.le

theorem determinant_rounding_end {ι : Type*} [DecidableEq ι] (t s : Finset ι)
    (q : ι→ℝ) (n : ℕ) (hn : 0<n) (hnd : ¬4∣n)
    (hsub : t⊆s) (hside : (∑ i∈t,q i)=1) {ε : ℝ} (he : 0≤ε)
    (herror : ∑ i∈s, |q i-4/(n:ℝ)| ≤ 35*Real.sqrt ε) :
    1/(1225*(n:ℝ)^2)≤ε := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have A : |1-4*(t.card:ℝ)/n| = |∑ i∈t,(q i-4/(n:ℝ))| := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,hside,nsmul_eq_mul]
    congr 1
    ring
  have B : |∑ i∈t,(q i-4/(n:ℝ))|≤ ∑ i∈s, |q i-4/(n:ℝ)| := by
    calc
      _ ≤ ∑ i∈t, |q i-4/(n:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>abs_nonneg _)
  have C : 1/(n:ℝ)≤35*Real.sqrt ε :=
    (integer_step_gap hn hnd).trans (A.le.trans (B.trans herror))
  have H : (1/(n:ℝ))^2≤(35*Real.sqrt ε)^2 := by
    gcongr
  rw [mul_pow,Real.sq_sqrt he] at H
  calc
    1/(1225*(n:ℝ)^2) = (1/(n:ℝ))^2/1225 := by field_simp
    _ ≤ ε := (div_le_iff₀ (by norm_num)).2 (by nlinarith only [H])

theorem inverse_square_linear (t : ℝ) (ht : 0≤t) :
    1-2*t≤(1+t)⁻¹^2 := by
  have hp : 0<(1+t)^2 := by positivity
  rw [inv_pow,inv_eq_one_div,le_div_iff₀ hp]
  nlinarith only [sq_nonneg t,mul_nonneg (sq_nonneg t) ht]

theorem construction_endpoint {n A : ℝ} (hn : 0<n)
    (hA : 32/n^3*(1+448/n^2)⁻¹^2≤A) : 1-n^3*A/32≤896/n^2 := by
  have ht : 0≤448/n^2 := by positivity
  have H := inverse_square_linear _ ht
  have H' := mul_le_mul_of_nonneg_left (H.trans (show _ ≤ (1+448/n^2)⁻¹^2 from le_rfl)) (show 0≤32/n^3 by positivity)
  have H'' := H'.trans hA
  have H''' := mul_le_mul_of_nonneg_left H'' (show 0≤n^3/32 by positivity)
  have e : n^3/32*(32/n^3*(1-2*(448/n^2)))=1-896/n^2 := by field_simp; ring
  rw [e] at H'''
  linarith only [H''']

#print axioms determinant_rounding_end
#print axioms construction_endpoint
end OSP.HeilbronnRounding
