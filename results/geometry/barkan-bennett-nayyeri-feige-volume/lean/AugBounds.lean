import AffineDet
import Bounds
namespace BBN
open Matrix Finset
open scoped BigOperators

noncomputable def aug {d : Nat} (p : Fin (d+1)→ED d) (t : ℝ) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    fun i j=>Fin.cases t (fun i=>p j i) i

theorem aug_det {d : Nat} (p : Fin (d+1)→ED d) (t : ℝ) :
    (aug p t).det=t*(affMatrix p).det := by
  have H := Matrix.det_updateRow_smul (affMatrix p) 0 t (affMatrix p 0)
  rw [Matrix.updateRow_eq_self] at H
  have h : (affMatrix p).updateRow 0 (t • affMatrix p 0)=aug p t := by
    ext i j
    refine Fin.cases ?_ (fun i=>?_) i
    · simp [affMatrix,aug]
    · simp [affMatrix,aug,Fin.succ_ne_zero]
  rwa [h] at H

theorem aug_gram_trace {d : Nat} (p : Fin (d+1)→ED d) (t : ℝ) :
    ((aug p t)ᵀ*(aug p t)).trace=(d+1:ℝ)*t^2+∑ i,‖p i‖^2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  have H (i : Fin (d+1)) : (∑ j, aug p t j i*aug p t j i)=t^2+‖p i‖^2 := by
    rw [Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
    simp [aug,pow_two]
  simp_rw [H,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem aug_det_bound {d : Nat} (p : Fin (d+1)→ED d) (t B : ℝ)
    (hB : (∑ i, ‖p i‖^2)≤B) :
    t^2*rawVolume p^2≤(((d+1:ℝ)*t^2+B)/(d+1:ℝ))^(d+1) := by
  let A := aug p t
  have hA : (Aᵀ*A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self A
  have H := PSD_det_le_trace (d+1) (by omega) _ hA
  rw [Matrix.det_mul,Matrix.det_transpose,←pow_two] at H
  change (aug p t).det^2≤(((aug p t)ᵀ*(aug p t)).trace/(d+1:Nat))^(d+1) at H
  rw [aug_det,mul_pow,←sq_abs ((affMatrix p).det),←rawVolume_affine,aug_gram_trace] at H
  push_cast at H
  apply H.trans
  apply pow_le_pow_left₀
  · positivity
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem centered_ball_raw_bound {d : Nat} (hd : 0<d) (p : Fin (d+1)→ED d)
    (h : ∀ i, ‖p i‖≤1) :
    rawVolume p^2≤(d+1:ℝ)*(((d+1:ℝ)/(d:ℝ))^d) := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hsum : ∑ i,‖p i‖^2≤(d+1:ℝ) := by
    calc
      _ ≤ ∑ _ : Fin (d+1),(1:ℝ) := sum_le_sum (fun i _=>by nlinarith [norm_nonneg (p i),sq_nonneg (‖p i‖-1),h i])
      _ = _ := by simp
  have H := aug_det_bound p (Real.sqrt (1/(d:ℝ))) (d+1:ℝ) hsum
  rw [Real.sq_sqrt (by positivity : 0≤1/(d:ℝ))] at H
  have he : (((d+1:ℝ)*(1/(d:ℝ))+(d+1))/(d+1:ℝ)) = (d+1:ℝ)/(d:ℝ) := by
    field_simp
    ring
  rw [he,pow_succ ((d+1:ℝ)/(d:ℝ)) d] at H
  have H' := mul_le_mul_of_nonneg_left H hd'.le
  have hc : (d:ℝ)*((1/(d:ℝ))*rawVolume p^2)=rawVolume p^2 := by field_simp
  have hcc : (d:ℝ)*((((d+1:ℝ)/(d:ℝ))^d)*((d+1:ℝ)/(d:ℝ))) =
      (d+1:ℝ)*(((d+1:ℝ)/(d:ℝ))^d) := by field_simp
  rw [hc,hcc] at H'
  exact H'

theorem centered_leaf_raw_bound {d : Nat} (p : Fin (d+1)→ED d)
    (h : ∑ i,‖p i‖^2≤(2:ℝ)*d) :
    rawVolume p^2≤(d+1:ℝ)*2^d := by
  have hk : (0:ℝ)<(d+1:ℝ) := by positivity
  have H := aug_det_bound p (Real.sqrt (2/(d+1:ℝ))) (2*(d:ℝ)) h
  rw [Real.sq_sqrt (by positivity : 0≤2/(d+1:ℝ))] at H
  have he : (((d+1:ℝ)*(2/(d+1:ℝ))+2*(d:ℝ))/(d+1:ℝ))=(2:ℝ) := by field_simp; ring
  rw [he,pow_succ (2:ℝ) d] at H
  have H' := mul_le_mul_of_nonneg_left H (show 0≤(d+1:ℝ)/2 by positivity)
  have hc : ((d+1:ℝ)/2)*((2/(d+1:ℝ))*rawVolume p^2)=rawVolume p^2 := by field_simp
  rw [hc] at H'
  calc
    _ ≤ ((d+1:ℝ)/2)*(2^d*2) := H'
    _ = _ := by ring

#print axioms aug_det_bound
#print axioms centered_ball_raw_bound
#print axioms centered_leaf_raw_bound
end BBN
