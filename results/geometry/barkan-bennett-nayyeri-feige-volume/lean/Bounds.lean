import Geometry
import Mathlib.Analysis.MeanInequalities
namespace BBN
open Matrix Finset
open scoped RealInnerProductSpace BigOperators

theorem prod_le_avg_pow (d : Nat) (hd : 0<d) (z : Fin d→ℝ) (hz : ∀ i, 0≤z i) :
    (∏ i,z i)≤((∑ i,z i)/(d:ℝ))^d := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have H := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin d)) (fun _=> (1:ℝ)) z
    (by intro i hi; norm_num)
    (by simp; exact hd) (fun i _=>hz i)
  simp only [Real.rpow_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at H
  have hp : 0≤∏ i,z i := Finset.prod_nonneg (fun i _=> hz i)
  have H' := pow_le_pow_left₀ (Real.rpow_nonneg hp _) H d
  rw [←Real.rpow_mul_natCast hp,inv_mul_cancel₀ (ne_of_gt hd'),Real.rpow_one] at H'
  exact H'

theorem PSD_det_le_trace (d : Nat) (hd : 0<d) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) : A.det≤(A.trace/(d:ℝ))^d := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues,hA.isHermitian.trace_eq_sum_eigenvalues]
  exact prod_le_avg_pow d hd _ hA.eigenvalues_nonneg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram_trace (d : Nat) (v : Fin d→E) :
    (Matrix.gram ℝ v).trace=∑ i,‖v i‖^2 := by
  simp [Matrix.trace,real_inner_self_eq_norm_sq]

theorem volume_gram_bound (d : Nat) (hd : 0<d) (p : Fin (d+1)→E) (C : ℝ)
    (hC : 0≤C) (h : ∑ i,‖edges p i‖^2≤C) :
    volume p ≤ Real.sqrt ((C/(d:ℝ))^d) / (Nat.factorial d:ℝ) := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have H := PSD_det_le_trace d hd _ (Matrix.posSemidef_gram ℝ (edges p))
  rw [gram_trace] at H
  have hsum : 0≤∑ i, ‖edges p i‖^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  have H' := pow_le_pow_left₀ (div_nonneg hsum hd'.le) (div_le_div_of_nonneg_right h hd'.le) d
  unfold volume rawVolume
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (H.trans H')) (factorial_pos d).le

theorem volume_norm_edge_bound (d : Nat) (hd : 0<d) (p : Fin (d+1)→E)
    (R : ℝ) (hR : 0≤R) (h : ∀ i,‖edges p i‖≤R) :
    volume p≤R^d/(Nat.factorial d : ℝ) := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have H : ∑ i,‖edges p i‖^2≤(d:ℝ)*R^2 := by
    calc
      _ ≤ ∑ _ : Fin d,R^2 := sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
      _ = _ := by simp
  have K := volume_gram_bound d hd p ((d:ℝ)*R^2) (by positivity) H
  rw [mul_div_cancel_left₀ _ (ne_of_gt hd'),←pow_mul,Nat.mul_comm 2 d,pow_mul,Real.sqrt_sq (pow_nonneg hR d)] at K
  exact K

#print axioms PSD_det_le_trace
#print axioms volume_gram_bound
end BBN
